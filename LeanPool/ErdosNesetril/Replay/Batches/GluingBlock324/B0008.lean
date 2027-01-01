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
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Replay.Keys.P026
public import LeanPool.ErdosNesetril.Replay.Keys.P027

public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P024

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block324.Rows056From000

open EN.Certificate.ReplayGluingRows.Block324
    EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e



/-- The pattern keys and flag relabelings for row 062 starting at column 000. -/
noncomputable def Row062From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11234 v14010;v11214 v13983;v111\
    87 v13950;v11106 v13918;v11154 v13872;v11241 v14023;v10309 v11231;v10283 v11210;v10328 v11237;\
    v10315 v11210;v10335 v11237;v14652 v14870;v14658 v14821;v14662 v14863;v14669 v14877;v14656 v14\
    775;v14673 v14853;v13567 v14007;v13473 v13979;v13579 v14019;v13586 v14013;v13527 v13979;v1359\
    3 v14019;v14873 v15123;v14776 v15012;v14848 v15098;v14816 v15117;v14717 v14951;v14822 v15011;v\
    14854 v15042;v02775;v02702;v02757"

/-- The serialization and relabeling witnesses for row 062 from column 000. -/
noncomputable def Row062From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11234/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove256 v14010/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove558;v11214/EN.Certif\
    icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove257 v13983/E\
    N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove559;\
    v11187/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.mask\
    Move256 v13950/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
    004.maskMove558;v11106/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
    es.Part0002.maskMove256 v13918/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
    .MaskMoves.Part0004.maskMove558;v11154/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
    e0806c6e.MaskMoves.Part0002.maskMove257 v13872/EN.Certificate.ReplayGluingRows.Block324.Shared\
    Rowsc2abe0806c6e.MaskMoves.Part0004.maskMove559;v11241/EN.Certificate.ReplayGluingRows.Block32\
    4.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove257 v14023/EN.Certificate.ReplayGluingRows\
    .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove559;v10309/EN.Certificate.ReplayGl\
    uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove270 v11231/EN.Certificate.\
    ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove571;v10283/EN.Cert\
    ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove270 v11210\
    /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove57\
    1;v10328/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.ma\
    skMove270 v11237/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0004.maskMove571;v10315/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0002.maskMove271 v11210/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0004.maskMove572;v10335/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0002.maskMove270 v11237/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0004.maskMove572;v14652/EN.Certificate.ReplayGluingRows.Block\
    324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove283 v14870/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove576;v14658/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove277 v14821/EN.Certificat\
    e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove575;v14662/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove283 v148\
    63/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove\
    576;v14669/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.\
    maskMove279 v14877/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0004.maskMove576;v14656/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
    kMoves.Part0002.maskMove284 v14775/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
    6c6e.MaskMoves.Part0004.maskMove575;v14673/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
    c2abe0806c6e.MaskMoves.Part0002.maskMove283 v14853/EN.Certificate.ReplayGluingRows.Block324.Sh\
    aredRowsc2abe0806c6e.MaskMoves.Part0004.maskMove575;v13567/EN.Certificate.ReplayGluingRows.Blo\
    ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove299 v14007/EN.Certificate.ReplayGluing\
    Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove595;v13473/EN.Certificate.Repl\
    ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove299 v13979/EN.Certific\
    ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove595;v13579/EN.\
    Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove299 v1\
    4019/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMo\
    ve595;v13586/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
    2.maskMove299 v14013/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
    .Part0004.maskMove595;v13527/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
    askMoves.Part0002.maskMove299 v13979/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0004.maskMove596;v13593/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
    wsc2abe0806c6e.MaskMoves.Part0002.maskMove299 v14019/EN.Certificate.ReplayGluingRows.Block324.\
    SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove596;v14873/EN.Certificate.ReplayGluingRows.B\
    lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove303 v15123/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove600;v14776/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove304 v15012/EN.Certif\
    icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove599;v14848/E\
    N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove303 \
    v15098/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.mask\
    Move599;v14816/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
    002.maskMove303 v15117/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
    es.Part0004.maskMove599;v14717/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
    .MaskMoves.Part0002.maskMove303 v14951/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
    e0806c6e.MaskMoves.Part0004.maskMove599;v14822/EN.Certificate.ReplayGluingRows.Block324.Shared\
    Rowsc2abe0806c6e.MaskMoves.Part0002.maskMove304 v15011/EN.Certificate.ReplayGluingRows.Block32\
    4.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove600;v14854/EN.Certificate.ReplayGluingRows\
    .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove304 v15042/EN.Certificate.ReplayGl\
    uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove600;v02775/EN.Certificate.\
    ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove31;v02702/EN.Certi\
    ficate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove30;v02757/E\
    N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove30"

/-- The block column at an offset from column 000 in row 062. -/
noncomputable def Row062From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 062 from column 000. -/
abbrev Row062From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 62) (Row062From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row062From000Witnesses[j.val]?.getD []) (Row062From000[j.val]?.getD ([], [])).1 = true

theorem Row062From000Slice0Cell0 : Row062From000Claim (indexAfter (n := 95) 62 (indexFromSlice
    (0 : Fin ((33 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 62) (Row062From000Column (indexAfter
    (n := 95) 62 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template214
      (Row062From000Witnesses[(indexAfter (n := 95) 62 (indexFromSlice (0 : Fin ((33 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row062From000[(indexAfter (n := 95) 62 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row062From000Slice0Cell1 : Row062From000Claim (indexAfter (n := 95) 62 (indexFromSlice
    (0 : Fin ((33 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 62) (Row062From000Column (indexAfter
    (n := 95) 62 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template214
      (Row062From000Witnesses[(indexAfter (n := 95) 62 (indexFromSlice (0 : Fin ((33 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row062From000[(indexAfter (n := 95) 62 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row062From000Slice0Cell2 : Row062From000Claim (indexAfter (n := 95) 62 (indexFromSlice
    (0 : Fin ((33 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 62) (Row062From000Column (indexAfter
    (n := 95) 62 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template214
      (Row062From000Witnesses[(indexAfter (n := 95) 62 (indexFromSlice (0 : Fin ((33 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row062From000[(indexAfter (n := 95) 62 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row062From000Slice0Cell3 : Row062From000Claim (indexAfter (n := 95) 62 (indexFromSlice
    (0 : Fin ((33 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 62) (Row062From000Column (indexAfter
    (n := 95) 62 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template214
      (Row062From000Witnesses[(indexAfter (n := 95) 62 (indexFromSlice (0 : Fin ((33 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row062From000[(indexAfter (n := 95) 62 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row062From000Slice0Cell4 : Row062From000Claim (indexAfter (n := 95) 62 (indexFromSlice
    (0 : Fin ((33 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 62) (Row062From000Column (indexAfter
    (n := 95) 62 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template214
      (Row062From000Witnesses[(indexAfter (n := 95) 62 (indexFromSlice (0 : Fin ((33 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row062From000[(indexAfter (n := 95) 62 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row062From000Slice0Cell5 : Row062From000Claim (indexAfter (n := 95) 62 (indexFromSlice
    (0 : Fin ((33 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 62) (Row062From000Column (indexAfter
    (n := 95) 62 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template214
      (Row062From000Witnesses[(indexAfter (n := 95) 62 (indexFromSlice (0 : Fin ((33 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row062From000[(indexAfter (n := 95) 62 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row062From000Slice0Cell6 : Row062From000Claim (indexAfter (n := 95) 62 (indexFromSlice
    (0 : Fin ((33 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 62) (Row062From000Column (indexAfter
    (n := 95) 62 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template215
      (Row062From000Witnesses[(indexAfter (n := 95) 62 (indexFromSlice (0 : Fin ((33 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row062From000[(indexAfter (n := 95) 62 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row062From000Slice0Cell7 : Row062From000Claim (indexAfter (n := 95) 62 (indexFromSlice
    (0 : Fin ((33 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 62) (Row062From000Column (indexAfter
    (n := 95) 62 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template215
      (Row062From000Witnesses[(indexAfter (n := 95) 62 (indexFromSlice (0 : Fin ((33 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row062From000[(indexAfter (n := 95) 62 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row062From000Slice0Cell8 : Row062From000Claim (indexAfter (n := 95) 62 (indexFromSlice
    (0 : Fin ((33 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 62) (Row062From000Column (indexAfter
    (n := 95) 62 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template215
      (Row062From000Witnesses[(indexAfter (n := 95) 62 (indexFromSlice (0 : Fin ((33 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row062From000[(indexAfter (n := 95) 62 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row062From000Slice0Cell9 : Row062From000Claim (indexAfter (n := 95) 62 (indexFromSlice
    (0 : Fin ((33 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 62) (Row062From000Column (indexAfter
    (n := 95) 62 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template215
      (Row062From000Witnesses[(indexAfter (n := 95) 62 (indexFromSlice (0 : Fin ((33 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row062From000[(indexAfter (n := 95) 62 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row062From000Slice0Cell10 : Row062From000Claim (indexAfter (n := 95) 62 (indexFromSlice
    (0 : Fin ((33 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 62) (Row062From000Column (indexAfter
    (n := 95) 62 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template215
      (Row062From000Witnesses[(indexAfter (n := 95) 62 (indexFromSlice (0 : Fin ((33 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row062From000[(indexAfter (n := 95) 62 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row062From000Slice0Cell11 : Row062From000Claim (indexAfter (n := 95) 62 (indexFromSlice
    (0 : Fin ((33 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 62) (Row062From000Column (indexAfter
    (n := 95) 62 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template216
      (Row062From000Witnesses[(indexAfter (n := 95) 62 (indexFromSlice (0 : Fin ((33 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row062From000[(indexAfter (n := 95) 62 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row062From000Slice0Cell12 : Row062From000Claim (indexAfter (n := 95) 62 (indexFromSlice
    (0 : Fin ((33 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 62) (Row062From000Column (indexAfter
    (n := 95) 62 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template216
      (Row062From000Witnesses[(indexAfter (n := 95) 62 (indexFromSlice (0 : Fin ((33 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row062From000[(indexAfter (n := 95) 62 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row062From000Slice0Cell13 : Row062From000Claim (indexAfter (n := 95) 62 (indexFromSlice
    (0 : Fin ((33 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 62) (Row062From000Column (indexAfter
    (n := 95) 62 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template216
      (Row062From000Witnesses[(indexAfter (n := 95) 62 (indexFromSlice (0 : Fin ((33 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row062From000[(indexAfter (n := 95) 62 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row062From000Slice0Cell14 : Row062From000Claim (indexAfter (n := 95) 62 (indexFromSlice
    (0 : Fin ((33 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 62) (Row062From000Column (indexAfter
    (n := 95) 62 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template216
      (Row062From000Witnesses[(indexAfter (n := 95) 62 (indexFromSlice (0 : Fin ((33 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row062From000[(indexAfter (n := 95) 62 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row062From000Slice0Cell15 : Row062From000Claim (indexAfter (n := 95) 62 (indexFromSlice
    (0 : Fin ((33 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 62) (Row062From000Column (indexAfter
    (n := 95) 62 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template216
      (Row062From000Witnesses[(indexAfter (n := 95) 62 (indexFromSlice (0 : Fin ((33 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row062From000[(indexAfter (n := 95) 62 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row062From000Slice0 : ∀ j : Fin (indexSliceWidth 33 (0 : Fin ((33 + 15) / 16))),
    Row062From000Claim (indexAfter (n := 95) 62 (indexFromSlice (0 : Fin ((33 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row062From000Slice0Cell0
  · exact Row062From000Slice0Cell1
  · exact Row062From000Slice0Cell2
  · exact Row062From000Slice0Cell3
  · exact Row062From000Slice0Cell4
  · exact Row062From000Slice0Cell5
  · exact Row062From000Slice0Cell6
  · exact Row062From000Slice0Cell7
  · exact Row062From000Slice0Cell8
  · exact Row062From000Slice0Cell9
  · exact Row062From000Slice0Cell10
  · exact Row062From000Slice0Cell11
  · exact Row062From000Slice0Cell12
  · exact Row062From000Slice0Cell13
  · exact Row062From000Slice0Cell14
  · exact Row062From000Slice0Cell15

theorem Row062From000Slice1Cell0 : Row062From000Claim (indexAfter (n := 95) 62 (indexFromSlice
    (1 : Fin ((33 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 62) (Row062From000Column (indexAfter
    (n := 95) 62 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template216
      (Row062From000Witnesses[(indexAfter (n := 95) 62 (indexFromSlice (1 : Fin ((33 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row062From000[(indexAfter (n := 95) 62 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row062From000Slice1Cell1 : Row062From000Claim (indexAfter (n := 95) 62 (indexFromSlice
    (1 : Fin ((33 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 62) (Row062From000Column (indexAfter
    (n := 95) 62 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template217
      (Row062From000Witnesses[(indexAfter (n := 95) 62 (indexFromSlice (1 : Fin ((33 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row062From000[(indexAfter (n := 95) 62 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row062From000Slice1Cell2 : Row062From000Claim (indexAfter (n := 95) 62 (indexFromSlice
    (1 : Fin ((33 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 62) (Row062From000Column (indexAfter
    (n := 95) 62 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template217
      (Row062From000Witnesses[(indexAfter (n := 95) 62 (indexFromSlice (1 : Fin ((33 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row062From000[(indexAfter (n := 95) 62 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row062From000Slice1Cell3 : Row062From000Claim (indexAfter (n := 95) 62 (indexFromSlice
    (1 : Fin ((33 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 62) (Row062From000Column (indexAfter
    (n := 95) 62 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template217
      (Row062From000Witnesses[(indexAfter (n := 95) 62 (indexFromSlice (1 : Fin ((33 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row062From000[(indexAfter (n := 95) 62 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row062From000Slice1Cell4 : Row062From000Claim (indexAfter (n := 95) 62 (indexFromSlice
    (1 : Fin ((33 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 62) (Row062From000Column (indexAfter
    (n := 95) 62 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template217
      (Row062From000Witnesses[(indexAfter (n := 95) 62 (indexFromSlice (1 : Fin ((33 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row062From000[(indexAfter (n := 95) 62 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row062From000Slice1Cell5 : Row062From000Claim (indexAfter (n := 95) 62 (indexFromSlice
    (1 : Fin ((33 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 62) (Row062From000Column (indexAfter
    (n := 95) 62 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template217
      (Row062From000Witnesses[(indexAfter (n := 95) 62 (indexFromSlice (1 : Fin ((33 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row062From000[(indexAfter (n := 95) 62 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row062From000Slice1Cell6 : Row062From000Claim (indexAfter (n := 95) 62 (indexFromSlice
    (1 : Fin ((33 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 62) (Row062From000Column (indexAfter
    (n := 95) 62 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template217
      (Row062From000Witnesses[(indexAfter (n := 95) 62 (indexFromSlice (1 : Fin ((33 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row062From000[(indexAfter (n := 95) 62 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row062From000Slice1Cell7 : Row062From000Claim (indexAfter (n := 95) 62 (indexFromSlice
    (1 : Fin ((33 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 62) (Row062From000Column (indexAfter
    (n := 95) 62 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template218
      (Row062From000Witnesses[(indexAfter (n := 95) 62 (indexFromSlice (1 : Fin ((33 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row062From000[(indexAfter (n := 95) 62 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row062From000Slice1Cell8 : Row062From000Claim (indexAfter (n := 95) 62 (indexFromSlice
    (1 : Fin ((33 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 62) (Row062From000Column (indexAfter
    (n := 95) 62 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template218
      (Row062From000Witnesses[(indexAfter (n := 95) 62 (indexFromSlice (1 : Fin ((33 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row062From000[(indexAfter (n := 95) 62 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row062From000Slice1Cell9 : Row062From000Claim (indexAfter (n := 95) 62 (indexFromSlice
    (1 : Fin ((33 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 62) (Row062From000Column (indexAfter
    (n := 95) 62 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template218
      (Row062From000Witnesses[(indexAfter (n := 95) 62 (indexFromSlice (1 : Fin ((33 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row062From000[(indexAfter (n := 95) 62 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row062From000Slice1Cell10 : Row062From000Claim (indexAfter (n := 95) 62 (indexFromSlice
    (1 : Fin ((33 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 62) (Row062From000Column (indexAfter
    (n := 95) 62 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template218
      (Row062From000Witnesses[(indexAfter (n := 95) 62 (indexFromSlice (1 : Fin ((33 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row062From000[(indexAfter (n := 95) 62 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row062From000Slice1Cell11 : Row062From000Claim (indexAfter (n := 95) 62 (indexFromSlice
    (1 : Fin ((33 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 62) (Row062From000Column (indexAfter
    (n := 95) 62 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template218
      (Row062From000Witnesses[(indexAfter (n := 95) 62 (indexFromSlice (1 : Fin ((33 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row062From000[(indexAfter (n := 95) 62 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row062From000Slice1Cell12 : Row062From000Claim (indexAfter (n := 95) 62 (indexFromSlice
    (1 : Fin ((33 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 62) (Row062From000Column (indexAfter
    (n := 95) 62 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template218
      (Row062From000Witnesses[(indexAfter (n := 95) 62 (indexFromSlice (1 : Fin ((33 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row062From000[(indexAfter (n := 95) 62 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row062From000Slice1Cell13 : Row062From000Claim (indexAfter (n := 95) 62 (indexFromSlice
    (1 : Fin ((33 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 62) (Row062From000Column (indexAfter
    (n := 95) 62 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template218
      (Row062From000Witnesses[(indexAfter (n := 95) 62 (indexFromSlice (1 : Fin ((33 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row062From000[(indexAfter (n := 95) 62 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row062From000Slice1Cell14 : Row062From000Claim (indexAfter (n := 95) 62 (indexFromSlice
    (1 : Fin ((33 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 62) (Row062From000Column (indexAfter
    (n := 95) 62 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template219
      (Row062From000Witnesses[(indexAfter (n := 95) 62 (indexFromSlice (1 : Fin ((33 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row062From000[(indexAfter (n := 95) 62 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row062From000Slice1Cell15 : Row062From000Claim (indexAfter (n := 95) 62 (indexFromSlice
    (1 : Fin ((33 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 62) (Row062From000Column (indexAfter
    (n := 95) 62 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template219
      (Row062From000Witnesses[(indexAfter (n := 95) 62 (indexFromSlice (1 : Fin ((33 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row062From000[(indexAfter (n := 95) 62 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row062From000Slice1 : ∀ j : Fin (indexSliceWidth 33 (1 : Fin ((33 + 15) / 16))),
    Row062From000Claim (indexAfter (n := 95) 62 (indexFromSlice (1 : Fin ((33 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row062From000Slice1Cell0
  · exact Row062From000Slice1Cell1
  · exact Row062From000Slice1Cell2
  · exact Row062From000Slice1Cell3
  · exact Row062From000Slice1Cell4
  · exact Row062From000Slice1Cell5
  · exact Row062From000Slice1Cell6
  · exact Row062From000Slice1Cell7
  · exact Row062From000Slice1Cell8
  · exact Row062From000Slice1Cell9
  · exact Row062From000Slice1Cell10
  · exact Row062From000Slice1Cell11
  · exact Row062From000Slice1Cell12
  · exact Row062From000Slice1Cell13
  · exact Row062From000Slice1Cell14
  · exact Row062From000Slice1Cell15

theorem Row062From000Slice2Cell0 : Row062From000Claim (indexAfter (n := 95) 62 (indexFromSlice
    (2 : Fin ((33 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 62) (Row062From000Column (indexAfter
    (n := 95) 62 (indexFromSlice (2 : Fin ((33 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template219
      (Row062From000Witnesses[(indexAfter (n := 95) 62 (indexFromSlice (2 : Fin ((33 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row062From000[(indexAfter (n := 95) 62 (indexFromSlice (2 : Fin ((33 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row062From000Slice2 : ∀ j : Fin (indexSliceWidth 33 (2 : Fin ((33 + 15) / 16))),
    Row062From000Claim (indexAfter (n := 95) 62 (indexFromSlice (2 : Fin ((33 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row062From000Slice2Cell0

theorem Row062From000Tail : ∀ j : Fin 33, Row062From000Claim (indexAfter (n := 95) 62 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row062From000Slice0
  · exact Row062From000Slice1
  · exact Row062From000Slice2

theorem Row062From000Check : ∀ j : Fin 95, 62 ≤ j.val + 0 → Row062From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 62) Row062From000Tail j hupper


theorem Row062From000OK (j : Fin 95) (hupper : 62 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 62).val] = some F ∧
      decodeFlag root block.flags[(Row062From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row062From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row062From000Check j hupper)



/-- The pattern keys and flag relabelings for row 063 starting at column 000. -/
noncomputable def Row063From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11207 v13976;v11181 v1394\
      4;v11100 v13912;v11147 v13865;v11228 v14004;v10349 v11184;v10301 v11177;v10394 v11190;v1\
      0334 v11177;v10407 v11190;v14665 v14845;v14665 v14796;v14682 v14838;v14674 v14852;v1467\
      2 v14747;v14682 v14834;v13574 v13947;v13492 v13940;v13586 v13959;v13579 v13953;v13539 v1\
      3940;v13593 v13959;v14866 v15097;v14762 v14998;v14841 v15085;v14809 v15090;v14711 v14937\
      \x3bv14808 v14983;v14840 v15028;v02699;v02665;v02678"

/-- The serialization and relabeling witnesses for row 063 from column 000. -/
noncomputable def Row063From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11207/EN.Certificate.Repl\
      ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove256 v13976/EN.Ce\
      rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove55\
      8;v11181/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
      002.maskMove256 v13944/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
      askMoves.Part0004.maskMove558;v11100/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
      c2abe0806c6e.MaskMoves.Part0002.maskMove256 v13912/EN.Certificate.ReplayGluingRows.Block\
      324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove558;v11147/EN.Certificate.ReplayGl\
      uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove257 v13865/EN.Certif\
      icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove559;v1\
      1228/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.\
      maskMove256 v14004/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
      oves.Part0004.maskMove558;v10349/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
      e0806c6e.MaskMoves.Part0002.maskMove270 v11184/EN.Certificate.ReplayGluingRows.Block324.\
      SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove571;v10301/EN.Certificate.ReplayGluing\
      Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove271 v11177/EN.Certificat\
      e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove571;v10394\
      /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.mask\
      Move270 v11190/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
      .Part0004.maskMove571;v10334/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
      6c6e.MaskMoves.Part0002.maskMove271 v11177/EN.Certificate.ReplayGluingRows.Block324.Shar\
      edRowsc2abe0806c6e.MaskMoves.Part0004.maskMove572;v10407/EN.Certificate.ReplayGluingRows\
      .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove271 v11190/EN.Certificate.Re\
      playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove572;v14665/EN.\
      Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove\
      277 v14845/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
      t0004.maskMove576;v14665/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
      .MaskMoves.Part0002.maskMove276 v14796/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
      wsc2abe0806c6e.MaskMoves.Part0004.maskMove575;v14682/EN.Certificate.ReplayGluingRows.Blo\
      ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove286 v14838/EN.Certificate.Replay\
      GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove576;v14674/EN.Cert\
      ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove279 \
      v14852/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
      4.maskMove576;v14672/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
      kMoves.Part0002.maskMove284 v14747/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
      abe0806c6e.MaskMoves.Part0004.maskMove575;v14682/EN.Certificate.ReplayGluingRows.Block32\
      4.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove285 v14834/EN.Certificate.ReplayGlui\
      ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove576;v13574/EN.Certific\
      ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove300 v139\
      47/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.ma\
      skMove595;v13492/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
      es.Part0002.maskMove299 v13940/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
      806c6e.MaskMoves.Part0004.maskMove595;v13586/EN.Certificate.ReplayGluingRows.Block324.Sh\
      aredRowsc2abe0806c6e.MaskMoves.Part0002.maskMove300 v13959/EN.Certificate.ReplayGluingRo\
      ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove595;v13579/EN.Certificate.\
      ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove300 v13953/E\
      N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMo\
      ve595;v13539/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
      art0002.maskMove299 v13940/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
      6e.MaskMoves.Part0004.maskMove596;v13593/EN.Certificate.ReplayGluingRows.Block324.Shared\
      Rowsc2abe0806c6e.MaskMoves.Part0002.maskMove300 v13959/EN.Certificate.ReplayGluingRows.B\
      lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove596;v14866/EN.Certificate.Repl\
      ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove303 v15097/EN.Ce\
      rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove60\
      0;v14762/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
      002.maskMove304 v14998/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
      askMoves.Part0004.maskMove599;v14841/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
      c2abe0806c6e.MaskMoves.Part0002.maskMove303 v15085/EN.Certificate.ReplayGluingRows.Block\
      324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove600;v14809/EN.Certificate.ReplayGl\
      uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove303 v15090/EN.Certif\
      icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove600;v1\
      4711/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.\
      maskMove304 v14937/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
      oves.Part0004.maskMove599;v14808/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
      e0806c6e.MaskMoves.Part0002.maskMove304 v14983/EN.Certificate.ReplayGluingRows.Block324.\
      SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove600;v14840/EN.Certificate.ReplayGluing\
      Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove304 v15028/EN.Certificat\
      e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove600;v02699\
      /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.mask\
      Move31;v02665/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.\
      Part0000.maskMove31;v02678/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
      6e.MaskMoves.Part0000.maskMove31"

/-- The block column at an offset from column 000 in row 063. -/
noncomputable def Row063From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 063 from column 000. -/
abbrev Row063From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 63) (Row063From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row063From000Witnesses[j.val]?.getD []) (Row063From000[j.val]?.getD ([], [])).1 = true

theorem Row063From000Slice0Cell0 : Row063From000Claim (indexAfter (n := 95) 63 (indexFromSlice
    (0 : Fin ((32 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 63) (Row063From000Column (indexAfter
    (n := 95) 63 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template214
      (Row063From000Witnesses[(indexAfter (n := 95) 63 (indexFromSlice (0 : Fin ((32 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row063From000[(indexAfter (n := 95) 63 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row063From000Slice0Cell1 : Row063From000Claim (indexAfter (n := 95) 63 (indexFromSlice
    (0 : Fin ((32 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 63) (Row063From000Column (indexAfter
    (n := 95) 63 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template214
      (Row063From000Witnesses[(indexAfter (n := 95) 63 (indexFromSlice (0 : Fin ((32 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row063From000[(indexAfter (n := 95) 63 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row063From000Slice0Cell2 : Row063From000Claim (indexAfter (n := 95) 63 (indexFromSlice
    (0 : Fin ((32 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 63) (Row063From000Column (indexAfter
    (n := 95) 63 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template214
      (Row063From000Witnesses[(indexAfter (n := 95) 63 (indexFromSlice (0 : Fin ((32 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row063From000[(indexAfter (n := 95) 63 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row063From000Slice0Cell3 : Row063From000Claim (indexAfter (n := 95) 63 (indexFromSlice
    (0 : Fin ((32 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 63) (Row063From000Column (indexAfter
    (n := 95) 63 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template214
      (Row063From000Witnesses[(indexAfter (n := 95) 63 (indexFromSlice (0 : Fin ((32 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row063From000[(indexAfter (n := 95) 63 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row063From000Slice0Cell4 : Row063From000Claim (indexAfter (n := 95) 63 (indexFromSlice
    (0 : Fin ((32 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 63) (Row063From000Column (indexAfter
    (n := 95) 63 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template214
      (Row063From000Witnesses[(indexAfter (n := 95) 63 (indexFromSlice (0 : Fin ((32 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row063From000[(indexAfter (n := 95) 63 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row063From000Slice0Cell5 : Row063From000Claim (indexAfter (n := 95) 63 (indexFromSlice
    (0 : Fin ((32 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 63) (Row063From000Column (indexAfter
    (n := 95) 63 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template215
      (Row063From000Witnesses[(indexAfter (n := 95) 63 (indexFromSlice (0 : Fin ((32 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row063From000[(indexAfter (n := 95) 63 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row063From000Slice0Cell6 : Row063From000Claim (indexAfter (n := 95) 63 (indexFromSlice
    (0 : Fin ((32 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 63) (Row063From000Column (indexAfter
    (n := 95) 63 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template215
      (Row063From000Witnesses[(indexAfter (n := 95) 63 (indexFromSlice (0 : Fin ((32 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row063From000[(indexAfter (n := 95) 63 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row063From000Slice0Cell7 : Row063From000Claim (indexAfter (n := 95) 63 (indexFromSlice
    (0 : Fin ((32 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 63) (Row063From000Column (indexAfter
    (n := 95) 63 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template215
      (Row063From000Witnesses[(indexAfter (n := 95) 63 (indexFromSlice (0 : Fin ((32 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row063From000[(indexAfter (n := 95) 63 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row063From000Slice0Cell8 : Row063From000Claim (indexAfter (n := 95) 63 (indexFromSlice
    (0 : Fin ((32 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 63) (Row063From000Column (indexAfter
    (n := 95) 63 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template215
      (Row063From000Witnesses[(indexAfter (n := 95) 63 (indexFromSlice (0 : Fin ((32 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row063From000[(indexAfter (n := 95) 63 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row063From000Slice0Cell9 : Row063From000Claim (indexAfter (n := 95) 63 (indexFromSlice
    (0 : Fin ((32 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 63) (Row063From000Column (indexAfter
    (n := 95) 63 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template215
      (Row063From000Witnesses[(indexAfter (n := 95) 63 (indexFromSlice (0 : Fin ((32 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row063From000[(indexAfter (n := 95) 63 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row063From000Slice0Cell10 : Row063From000Claim (indexAfter (n := 95) 63 (indexFromSlice
    (0 : Fin ((32 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 63) (Row063From000Column (indexAfter
    (n := 95) 63 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template216
      (Row063From000Witnesses[(indexAfter (n := 95) 63 (indexFromSlice (0 : Fin ((32 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row063From000[(indexAfter (n := 95) 63 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row063From000Slice0Cell11 : Row063From000Claim (indexAfter (n := 95) 63 (indexFromSlice
    (0 : Fin ((32 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 63) (Row063From000Column (indexAfter
    (n := 95) 63 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template216
      (Row063From000Witnesses[(indexAfter (n := 95) 63 (indexFromSlice (0 : Fin ((32 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row063From000[(indexAfter (n := 95) 63 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row063From000Slice0Cell12 : Row063From000Claim (indexAfter (n := 95) 63 (indexFromSlice
    (0 : Fin ((32 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 63) (Row063From000Column (indexAfter
    (n := 95) 63 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template216
      (Row063From000Witnesses[(indexAfter (n := 95) 63 (indexFromSlice (0 : Fin ((32 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row063From000[(indexAfter (n := 95) 63 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row063From000Slice0Cell13 : Row063From000Claim (indexAfter (n := 95) 63 (indexFromSlice
    (0 : Fin ((32 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 63) (Row063From000Column (indexAfter
    (n := 95) 63 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template216
      (Row063From000Witnesses[(indexAfter (n := 95) 63 (indexFromSlice (0 : Fin ((32 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row063From000[(indexAfter (n := 95) 63 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row063From000Slice0Cell14 : Row063From000Claim (indexAfter (n := 95) 63 (indexFromSlice
    (0 : Fin ((32 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 63) (Row063From000Column (indexAfter
    (n := 95) 63 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template216
      (Row063From000Witnesses[(indexAfter (n := 95) 63 (indexFromSlice (0 : Fin ((32 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row063From000[(indexAfter (n := 95) 63 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row063From000Slice0Cell15 : Row063From000Claim (indexAfter (n := 95) 63 (indexFromSlice
    (0 : Fin ((32 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 63) (Row063From000Column (indexAfter
    (n := 95) 63 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template216
      (Row063From000Witnesses[(indexAfter (n := 95) 63 (indexFromSlice (0 : Fin ((32 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row063From000[(indexAfter (n := 95) 63 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row063From000Slice0 : ∀ j : Fin (indexSliceWidth 32 (0 : Fin ((32 + 15) / 16))),
    Row063From000Claim (indexAfter (n := 95) 63 (indexFromSlice (0 : Fin ((32 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row063From000Slice0Cell0
  · exact Row063From000Slice0Cell1
  · exact Row063From000Slice0Cell2
  · exact Row063From000Slice0Cell3
  · exact Row063From000Slice0Cell4
  · exact Row063From000Slice0Cell5
  · exact Row063From000Slice0Cell6
  · exact Row063From000Slice0Cell7
  · exact Row063From000Slice0Cell8
  · exact Row063From000Slice0Cell9
  · exact Row063From000Slice0Cell10
  · exact Row063From000Slice0Cell11
  · exact Row063From000Slice0Cell12
  · exact Row063From000Slice0Cell13
  · exact Row063From000Slice0Cell14
  · exact Row063From000Slice0Cell15

theorem Row063From000Slice1Cell0 : Row063From000Claim (indexAfter (n := 95) 63 (indexFromSlice
    (1 : Fin ((32 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 63) (Row063From000Column (indexAfter
    (n := 95) 63 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template217
      (Row063From000Witnesses[(indexAfter (n := 95) 63 (indexFromSlice (1 : Fin ((32 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row063From000[(indexAfter (n := 95) 63 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row063From000Slice1Cell1 : Row063From000Claim (indexAfter (n := 95) 63 (indexFromSlice
    (1 : Fin ((32 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 63) (Row063From000Column (indexAfter
    (n := 95) 63 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template217
      (Row063From000Witnesses[(indexAfter (n := 95) 63 (indexFromSlice (1 : Fin ((32 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row063From000[(indexAfter (n := 95) 63 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row063From000Slice1Cell2 : Row063From000Claim (indexAfter (n := 95) 63 (indexFromSlice
    (1 : Fin ((32 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 63) (Row063From000Column (indexAfter
    (n := 95) 63 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template217
      (Row063From000Witnesses[(indexAfter (n := 95) 63 (indexFromSlice (1 : Fin ((32 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row063From000[(indexAfter (n := 95) 63 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row063From000Slice1Cell3 : Row063From000Claim (indexAfter (n := 95) 63 (indexFromSlice
    (1 : Fin ((32 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 63) (Row063From000Column (indexAfter
    (n := 95) 63 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template217
      (Row063From000Witnesses[(indexAfter (n := 95) 63 (indexFromSlice (1 : Fin ((32 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row063From000[(indexAfter (n := 95) 63 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row063From000Slice1Cell4 : Row063From000Claim (indexAfter (n := 95) 63 (indexFromSlice
    (1 : Fin ((32 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 63) (Row063From000Column (indexAfter
    (n := 95) 63 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template217
      (Row063From000Witnesses[(indexAfter (n := 95) 63 (indexFromSlice (1 : Fin ((32 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row063From000[(indexAfter (n := 95) 63 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row063From000Slice1Cell5 : Row063From000Claim (indexAfter (n := 95) 63 (indexFromSlice
    (1 : Fin ((32 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 63) (Row063From000Column (indexAfter
    (n := 95) 63 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template217
      (Row063From000Witnesses[(indexAfter (n := 95) 63 (indexFromSlice (1 : Fin ((32 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row063From000[(indexAfter (n := 95) 63 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row063From000Slice1Cell6 : Row063From000Claim (indexAfter (n := 95) 63 (indexFromSlice
    (1 : Fin ((32 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 63) (Row063From000Column (indexAfter
    (n := 95) 63 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template218
      (Row063From000Witnesses[(indexAfter (n := 95) 63 (indexFromSlice (1 : Fin ((32 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row063From000[(indexAfter (n := 95) 63 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row063From000Slice1Cell7 : Row063From000Claim (indexAfter (n := 95) 63 (indexFromSlice
    (1 : Fin ((32 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 63) (Row063From000Column (indexAfter
    (n := 95) 63 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template218
      (Row063From000Witnesses[(indexAfter (n := 95) 63 (indexFromSlice (1 : Fin ((32 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row063From000[(indexAfter (n := 95) 63 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row063From000Slice1Cell8 : Row063From000Claim (indexAfter (n := 95) 63 (indexFromSlice
    (1 : Fin ((32 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 63) (Row063From000Column (indexAfter
    (n := 95) 63 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template218
      (Row063From000Witnesses[(indexAfter (n := 95) 63 (indexFromSlice (1 : Fin ((32 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row063From000[(indexAfter (n := 95) 63 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row063From000Slice1Cell9 : Row063From000Claim (indexAfter (n := 95) 63 (indexFromSlice
    (1 : Fin ((32 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 63) (Row063From000Column (indexAfter
    (n := 95) 63 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template218
      (Row063From000Witnesses[(indexAfter (n := 95) 63 (indexFromSlice (1 : Fin ((32 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row063From000[(indexAfter (n := 95) 63 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row063From000Slice1Cell10 : Row063From000Claim (indexAfter (n := 95) 63 (indexFromSlice
    (1 : Fin ((32 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 63) (Row063From000Column (indexAfter
    (n := 95) 63 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template218
      (Row063From000Witnesses[(indexAfter (n := 95) 63 (indexFromSlice (1 : Fin ((32 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row063From000[(indexAfter (n := 95) 63 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row063From000Slice1Cell11 : Row063From000Claim (indexAfter (n := 95) 63 (indexFromSlice
    (1 : Fin ((32 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 63) (Row063From000Column (indexAfter
    (n := 95) 63 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template218
      (Row063From000Witnesses[(indexAfter (n := 95) 63 (indexFromSlice (1 : Fin ((32 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row063From000[(indexAfter (n := 95) 63 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row063From000Slice1Cell12 : Row063From000Claim (indexAfter (n := 95) 63 (indexFromSlice
    (1 : Fin ((32 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 63) (Row063From000Column (indexAfter
    (n := 95) 63 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template218
      (Row063From000Witnesses[(indexAfter (n := 95) 63 (indexFromSlice (1 : Fin ((32 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row063From000[(indexAfter (n := 95) 63 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row063From000Slice1Cell13 : Row063From000Claim (indexAfter (n := 95) 63 (indexFromSlice
    (1 : Fin ((32 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 63) (Row063From000Column (indexAfter
    (n := 95) 63 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template219
      (Row063From000Witnesses[(indexAfter (n := 95) 63 (indexFromSlice (1 : Fin ((32 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row063From000[(indexAfter (n := 95) 63 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row063From000Slice1Cell14 : Row063From000Claim (indexAfter (n := 95) 63 (indexFromSlice
    (1 : Fin ((32 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 63) (Row063From000Column (indexAfter
    (n := 95) 63 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template219
      (Row063From000Witnesses[(indexAfter (n := 95) 63 (indexFromSlice (1 : Fin ((32 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row063From000[(indexAfter (n := 95) 63 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row063From000Slice1Cell15 : Row063From000Claim (indexAfter (n := 95) 63 (indexFromSlice
    (1 : Fin ((32 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 63) (Row063From000Column (indexAfter
    (n := 95) 63 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template219
      (Row063From000Witnesses[(indexAfter (n := 95) 63 (indexFromSlice (1 : Fin ((32 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row063From000[(indexAfter (n := 95) 63 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row063From000Slice1 : ∀ j : Fin (indexSliceWidth 32 (1 : Fin ((32 + 15) / 16))),
    Row063From000Claim (indexAfter (n := 95) 63 (indexFromSlice (1 : Fin ((32 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row063From000Slice1Cell0
  · exact Row063From000Slice1Cell1
  · exact Row063From000Slice1Cell2
  · exact Row063From000Slice1Cell3
  · exact Row063From000Slice1Cell4
  · exact Row063From000Slice1Cell5
  · exact Row063From000Slice1Cell6
  · exact Row063From000Slice1Cell7
  · exact Row063From000Slice1Cell8
  · exact Row063From000Slice1Cell9
  · exact Row063From000Slice1Cell10
  · exact Row063From000Slice1Cell11
  · exact Row063From000Slice1Cell12
  · exact Row063From000Slice1Cell13
  · exact Row063From000Slice1Cell14
  · exact Row063From000Slice1Cell15

theorem Row063From000Tail : ∀ j : Fin 32, Row063From000Claim (indexAfter (n := 95) 63 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row063From000Slice0
  · exact Row063From000Slice1

theorem Row063From000Check : ∀ j : Fin 95, 63 ≤ j.val + 0 → Row063From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 63) Row063From000Tail j hupper


theorem Row063From000OK (j : Fin 95) (hupper : 63 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 63).val] = some F ∧
      decodeFlag root block.flags[(Row063From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row063From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row063From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block324.Rows056From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block324.Rows064From000

open EN.Certificate.ReplayGluingRows.Block324
    EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e



/-- The pattern keys and flag relabelings for row 064 starting at column 000. -/
noncomputable def Row064From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11174 v13937;v11093 v13905;v1\
    1133 v13851;v11194 v13963;v10283 v11210;v10277 v11197;v10295 v11217;v10282 v11204;v10302 v1122\
    4;v14662 v14863;v14673 v14807;v14680 v14859;v14664 v14864;v14661 v14761;v14683 v14839;v13473 v\
    13979;v13459 v13966;v13499 v13993;v13506 v13986;v13466 v13973;v13513 v14000;v14848 v15098;v147\
    48 v14984;v14830 v15072;v14791 v15079;v14706 v14923;v14797 v14997;v14835 v15029;v02702;v02626;\
    v02647"

/-- The serialization and relabeling witnesses for row 064 from column 000. -/
noncomputable def Row064From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11174/EN.Certificate.ReplayGl\
    uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove256 v13937/EN.Certificate.\
    ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove558;v11093/EN.Cert\
    ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove256 v13905\
    /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove55\
    8;v11133/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.ma\
    skMove257 v13851/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0004.maskMove559;v11194/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0002.maskMove257 v13963/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0004.maskMove559;v10283/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0002.maskMove270 v11210/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0004.maskMove571;v10277/EN.Certificate.ReplayGluingRows.Block\
    324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove271 v11197/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove571;v10295/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove270 v11217/EN.Certificat\
    e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove571;v10282/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove271 v112\
    04/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove\
    571;v10302/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.\
    maskMove270 v11224/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0004.maskMove571;v14662/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
    kMoves.Part0002.maskMove283 v14863/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
    6c6e.MaskMoves.Part0004.maskMove576;v14673/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
    c2abe0806c6e.MaskMoves.Part0002.maskMove282 v14807/EN.Certificate.ReplayGluingRows.Block324.Sh\
    aredRowsc2abe0806c6e.MaskMoves.Part0004.maskMove575;v14680/EN.Certificate.ReplayGluingRows.Blo\
    ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove284 v14859/EN.Certificate.ReplayGluing\
    Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove576;v14664/EN.Certificate.Repl\
    ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove278 v14864/EN.Certific\
    ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove575;v14661/EN.\
    Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove284 v1\
    4761/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMo\
    ve575;v14683/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
    2.maskMove283 v14839/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
    .Part0004.maskMove575;v13473/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
    askMoves.Part0002.maskMove299 v13979/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0004.maskMove595;v13459/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
    wsc2abe0806c6e.MaskMoves.Part0002.maskMove299 v13966/EN.Certificate.ReplayGluingRows.Block324.\
    SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove595;v13499/EN.Certificate.ReplayGluingRows.B\
    lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove299 v13993/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove595;v13506/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove299 v13986/EN.Certif\
    icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove595;v13466/E\
    N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove299 \
    v13973/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.mask\
    Move595;v13513/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
    002.maskMove299 v14000/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
    es.Part0004.maskMove595;v14848/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
    .MaskMoves.Part0002.maskMove303 v15098/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
    e0806c6e.MaskMoves.Part0004.maskMove599;v14748/EN.Certificate.ReplayGluingRows.Block324.Shared\
    Rowsc2abe0806c6e.MaskMoves.Part0002.maskMove304 v14984/EN.Certificate.ReplayGluingRows.Block32\
    4.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove599;v14830/EN.Certificate.ReplayGluingRows\
    .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove303 v15072/EN.Certificate.ReplayGl\
    uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove599;v14791/EN.Certificate.\
    ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove303 v15079/EN.Cert\
    ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove599;v14706\
    /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove30\
    3 v14923/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.ma\
    skMove599;v14797/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0002.maskMove304 v14997/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0004.maskMove600;v14835/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0002.maskMove304 v15029/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0004.maskMove599;v02702/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0000.maskMove30;v02626/EN.Certificate.ReplayGluingRows.Block3\
    24.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove30;v02647/EN.Certificate.ReplayGluingRows\
    .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove30"

/-- The block column at an offset from column 000 in row 064. -/
noncomputable def Row064From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 064 from column 000. -/
abbrev Row064From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 64) (Row064From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row064From000Witnesses[j.val]?.getD []) (Row064From000[j.val]?.getD ([], [])).1 = true

theorem Row064From000Slice0Cell0 : Row064From000Claim (indexAfter (n := 95) 64 (indexFromSlice
    (0 : Fin ((31 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 64) (Row064From000Column (indexAfter
    (n := 95) 64 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template214
      (Row064From000Witnesses[(indexAfter (n := 95) 64 (indexFromSlice (0 : Fin ((31 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row064From000[(indexAfter (n := 95) 64 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row064From000Slice0Cell1 : Row064From000Claim (indexAfter (n := 95) 64 (indexFromSlice
    (0 : Fin ((31 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 64) (Row064From000Column (indexAfter
    (n := 95) 64 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template214
      (Row064From000Witnesses[(indexAfter (n := 95) 64 (indexFromSlice (0 : Fin ((31 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row064From000[(indexAfter (n := 95) 64 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row064From000Slice0Cell2 : Row064From000Claim (indexAfter (n := 95) 64 (indexFromSlice
    (0 : Fin ((31 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 64) (Row064From000Column (indexAfter
    (n := 95) 64 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template214
      (Row064From000Witnesses[(indexAfter (n := 95) 64 (indexFromSlice (0 : Fin ((31 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row064From000[(indexAfter (n := 95) 64 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row064From000Slice0Cell3 : Row064From000Claim (indexAfter (n := 95) 64 (indexFromSlice
    (0 : Fin ((31 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 64) (Row064From000Column (indexAfter
    (n := 95) 64 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template214
      (Row064From000Witnesses[(indexAfter (n := 95) 64 (indexFromSlice (0 : Fin ((31 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row064From000[(indexAfter (n := 95) 64 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row064From000Slice0Cell4 : Row064From000Claim (indexAfter (n := 95) 64 (indexFromSlice
    (0 : Fin ((31 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 64) (Row064From000Column (indexAfter
    (n := 95) 64 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template215
      (Row064From000Witnesses[(indexAfter (n := 95) 64 (indexFromSlice (0 : Fin ((31 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row064From000[(indexAfter (n := 95) 64 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row064From000Slice0Cell5 : Row064From000Claim (indexAfter (n := 95) 64 (indexFromSlice
    (0 : Fin ((31 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 64) (Row064From000Column (indexAfter
    (n := 95) 64 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template215
      (Row064From000Witnesses[(indexAfter (n := 95) 64 (indexFromSlice (0 : Fin ((31 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row064From000[(indexAfter (n := 95) 64 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row064From000Slice0Cell6 : Row064From000Claim (indexAfter (n := 95) 64 (indexFromSlice
    (0 : Fin ((31 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 64) (Row064From000Column (indexAfter
    (n := 95) 64 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template215
      (Row064From000Witnesses[(indexAfter (n := 95) 64 (indexFromSlice (0 : Fin ((31 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row064From000[(indexAfter (n := 95) 64 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row064From000Slice0Cell7 : Row064From000Claim (indexAfter (n := 95) 64 (indexFromSlice
    (0 : Fin ((31 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 64) (Row064From000Column (indexAfter
    (n := 95) 64 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template215
      (Row064From000Witnesses[(indexAfter (n := 95) 64 (indexFromSlice (0 : Fin ((31 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row064From000[(indexAfter (n := 95) 64 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row064From000Slice0Cell8 : Row064From000Claim (indexAfter (n := 95) 64 (indexFromSlice
    (0 : Fin ((31 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 64) (Row064From000Column (indexAfter
    (n := 95) 64 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template215
      (Row064From000Witnesses[(indexAfter (n := 95) 64 (indexFromSlice (0 : Fin ((31 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row064From000[(indexAfter (n := 95) 64 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row064From000Slice0Cell9 : Row064From000Claim (indexAfter (n := 95) 64 (indexFromSlice
    (0 : Fin ((31 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 64) (Row064From000Column (indexAfter
    (n := 95) 64 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template216
      (Row064From000Witnesses[(indexAfter (n := 95) 64 (indexFromSlice (0 : Fin ((31 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row064From000[(indexAfter (n := 95) 64 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row064From000Slice0Cell10 : Row064From000Claim (indexAfter (n := 95) 64 (indexFromSlice
    (0 : Fin ((31 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 64) (Row064From000Column (indexAfter
    (n := 95) 64 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template216
      (Row064From000Witnesses[(indexAfter (n := 95) 64 (indexFromSlice (0 : Fin ((31 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row064From000[(indexAfter (n := 95) 64 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row064From000Slice0Cell11 : Row064From000Claim (indexAfter (n := 95) 64 (indexFromSlice
    (0 : Fin ((31 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 64) (Row064From000Column (indexAfter
    (n := 95) 64 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template216
      (Row064From000Witnesses[(indexAfter (n := 95) 64 (indexFromSlice (0 : Fin ((31 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row064From000[(indexAfter (n := 95) 64 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row064From000Slice0Cell12 : Row064From000Claim (indexAfter (n := 95) 64 (indexFromSlice
    (0 : Fin ((31 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 64) (Row064From000Column (indexAfter
    (n := 95) 64 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template216
      (Row064From000Witnesses[(indexAfter (n := 95) 64 (indexFromSlice (0 : Fin ((31 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row064From000[(indexAfter (n := 95) 64 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row064From000Slice0Cell13 : Row064From000Claim (indexAfter (n := 95) 64 (indexFromSlice
    (0 : Fin ((31 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 64) (Row064From000Column (indexAfter
    (n := 95) 64 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template216
      (Row064From000Witnesses[(indexAfter (n := 95) 64 (indexFromSlice (0 : Fin ((31 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row064From000[(indexAfter (n := 95) 64 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row064From000Slice0Cell14 : Row064From000Claim (indexAfter (n := 95) 64 (indexFromSlice
    (0 : Fin ((31 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 64) (Row064From000Column (indexAfter
    (n := 95) 64 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template216
      (Row064From000Witnesses[(indexAfter (n := 95) 64 (indexFromSlice (0 : Fin ((31 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row064From000[(indexAfter (n := 95) 64 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row064From000Slice0Cell15 : Row064From000Claim (indexAfter (n := 95) 64 (indexFromSlice
    (0 : Fin ((31 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 64) (Row064From000Column (indexAfter
    (n := 95) 64 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template217
      (Row064From000Witnesses[(indexAfter (n := 95) 64 (indexFromSlice (0 : Fin ((31 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row064From000[(indexAfter (n := 95) 64 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row064From000Slice0 : ∀ j : Fin (indexSliceWidth 31 (0 : Fin ((31 + 15) / 16))),
    Row064From000Claim (indexAfter (n := 95) 64 (indexFromSlice (0 : Fin ((31 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row064From000Slice0Cell0
  · exact Row064From000Slice0Cell1
  · exact Row064From000Slice0Cell2
  · exact Row064From000Slice0Cell3
  · exact Row064From000Slice0Cell4
  · exact Row064From000Slice0Cell5
  · exact Row064From000Slice0Cell6
  · exact Row064From000Slice0Cell7
  · exact Row064From000Slice0Cell8
  · exact Row064From000Slice0Cell9
  · exact Row064From000Slice0Cell10
  · exact Row064From000Slice0Cell11
  · exact Row064From000Slice0Cell12
  · exact Row064From000Slice0Cell13
  · exact Row064From000Slice0Cell14
  · exact Row064From000Slice0Cell15

theorem Row064From000Slice1Cell0 : Row064From000Claim (indexAfter (n := 95) 64 (indexFromSlice
    (1 : Fin ((31 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 64) (Row064From000Column (indexAfter
    (n := 95) 64 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template217
      (Row064From000Witnesses[(indexAfter (n := 95) 64 (indexFromSlice (1 : Fin ((31 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row064From000[(indexAfter (n := 95) 64 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row064From000Slice1Cell1 : Row064From000Claim (indexAfter (n := 95) 64 (indexFromSlice
    (1 : Fin ((31 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 64) (Row064From000Column (indexAfter
    (n := 95) 64 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template217
      (Row064From000Witnesses[(indexAfter (n := 95) 64 (indexFromSlice (1 : Fin ((31 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row064From000[(indexAfter (n := 95) 64 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row064From000Slice1Cell2 : Row064From000Claim (indexAfter (n := 95) 64 (indexFromSlice
    (1 : Fin ((31 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 64) (Row064From000Column (indexAfter
    (n := 95) 64 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template217
      (Row064From000Witnesses[(indexAfter (n := 95) 64 (indexFromSlice (1 : Fin ((31 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row064From000[(indexAfter (n := 95) 64 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row064From000Slice1Cell3 : Row064From000Claim (indexAfter (n := 95) 64 (indexFromSlice
    (1 : Fin ((31 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 64) (Row064From000Column (indexAfter
    (n := 95) 64 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template217
      (Row064From000Witnesses[(indexAfter (n := 95) 64 (indexFromSlice (1 : Fin ((31 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row064From000[(indexAfter (n := 95) 64 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row064From000Slice1Cell4 : Row064From000Claim (indexAfter (n := 95) 64 (indexFromSlice
    (1 : Fin ((31 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 64) (Row064From000Column (indexAfter
    (n := 95) 64 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template217
      (Row064From000Witnesses[(indexAfter (n := 95) 64 (indexFromSlice (1 : Fin ((31 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row064From000[(indexAfter (n := 95) 64 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row064From000Slice1Cell5 : Row064From000Claim (indexAfter (n := 95) 64 (indexFromSlice
    (1 : Fin ((31 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 64) (Row064From000Column (indexAfter
    (n := 95) 64 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template218
      (Row064From000Witnesses[(indexAfter (n := 95) 64 (indexFromSlice (1 : Fin ((31 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row064From000[(indexAfter (n := 95) 64 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row064From000Slice1Cell6 : Row064From000Claim (indexAfter (n := 95) 64 (indexFromSlice
    (1 : Fin ((31 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 64) (Row064From000Column (indexAfter
    (n := 95) 64 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template218
      (Row064From000Witnesses[(indexAfter (n := 95) 64 (indexFromSlice (1 : Fin ((31 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row064From000[(indexAfter (n := 95) 64 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row064From000Slice1Cell7 : Row064From000Claim (indexAfter (n := 95) 64 (indexFromSlice
    (1 : Fin ((31 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 64) (Row064From000Column (indexAfter
    (n := 95) 64 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template218
      (Row064From000Witnesses[(indexAfter (n := 95) 64 (indexFromSlice (1 : Fin ((31 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row064From000[(indexAfter (n := 95) 64 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row064From000Slice1Cell8 : Row064From000Claim (indexAfter (n := 95) 64 (indexFromSlice
    (1 : Fin ((31 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 64) (Row064From000Column (indexAfter
    (n := 95) 64 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template218
      (Row064From000Witnesses[(indexAfter (n := 95) 64 (indexFromSlice (1 : Fin ((31 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row064From000[(indexAfter (n := 95) 64 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row064From000Slice1Cell9 : Row064From000Claim (indexAfter (n := 95) 64 (indexFromSlice
    (1 : Fin ((31 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 64) (Row064From000Column (indexAfter
    (n := 95) 64 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template218
      (Row064From000Witnesses[(indexAfter (n := 95) 64 (indexFromSlice (1 : Fin ((31 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row064From000[(indexAfter (n := 95) 64 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row064From000Slice1Cell10 : Row064From000Claim (indexAfter (n := 95) 64 (indexFromSlice
    (1 : Fin ((31 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 64) (Row064From000Column (indexAfter
    (n := 95) 64 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template218
      (Row064From000Witnesses[(indexAfter (n := 95) 64 (indexFromSlice (1 : Fin ((31 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row064From000[(indexAfter (n := 95) 64 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row064From000Slice1Cell11 : Row064From000Claim (indexAfter (n := 95) 64 (indexFromSlice
    (1 : Fin ((31 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 64) (Row064From000Column (indexAfter
    (n := 95) 64 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template218
      (Row064From000Witnesses[(indexAfter (n := 95) 64 (indexFromSlice (1 : Fin ((31 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row064From000[(indexAfter (n := 95) 64 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row064From000Slice1Cell12 : Row064From000Claim (indexAfter (n := 95) 64 (indexFromSlice
    (1 : Fin ((31 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 64) (Row064From000Column (indexAfter
    (n := 95) 64 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template219
      (Row064From000Witnesses[(indexAfter (n := 95) 64 (indexFromSlice (1 : Fin ((31 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row064From000[(indexAfter (n := 95) 64 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row064From000Slice1Cell13 : Row064From000Claim (indexAfter (n := 95) 64 (indexFromSlice
    (1 : Fin ((31 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 64) (Row064From000Column (indexAfter
    (n := 95) 64 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template219
      (Row064From000Witnesses[(indexAfter (n := 95) 64 (indexFromSlice (1 : Fin ((31 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row064From000[(indexAfter (n := 95) 64 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row064From000Slice1Cell14 : Row064From000Claim (indexAfter (n := 95) 64 (indexFromSlice
    (1 : Fin ((31 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 64) (Row064From000Column (indexAfter
    (n := 95) 64 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template219
      (Row064From000Witnesses[(indexAfter (n := 95) 64 (indexFromSlice (1 : Fin ((31 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row064From000[(indexAfter (n := 95) 64 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row064From000Slice1 : ∀ j : Fin (indexSliceWidth 31 (1 : Fin ((31 + 15) / 16))),
    Row064From000Claim (indexAfter (n := 95) 64 (indexFromSlice (1 : Fin ((31 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row064From000Slice1Cell0
  · exact Row064From000Slice1Cell1
  · exact Row064From000Slice1Cell2
  · exact Row064From000Slice1Cell3
  · exact Row064From000Slice1Cell4
  · exact Row064From000Slice1Cell5
  · exact Row064From000Slice1Cell6
  · exact Row064From000Slice1Cell7
  · exact Row064From000Slice1Cell8
  · exact Row064From000Slice1Cell9
  · exact Row064From000Slice1Cell10
  · exact Row064From000Slice1Cell11
  · exact Row064From000Slice1Cell12
  · exact Row064From000Slice1Cell13
  · exact Row064From000Slice1Cell14

theorem Row064From000Tail : ∀ j : Fin 31, Row064From000Claim (indexAfter (n := 95) 64 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row064From000Slice0
  · exact Row064From000Slice1

theorem Row064From000Check : ∀ j : Fin 95, 64 ≤ j.val + 0 → Row064From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 64) Row064From000Tail j hupper


theorem Row064From000OK (j : Fin 95) (hupper : 64 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 64).val] = some F ∧
      decodeFlag root block.flags[(Row064From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row064From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row064From000Check j hupper)



/-- The pattern keys and flag relabelings for row 065 starting at column 000. -/
noncomputable def Row065From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11080 v13899;v11087 v13844;v\
    11113 v13931;v10328 v11237;v10295 v11217;v10375 v11244;v10341 v11224;v10382 v11251;v14669 v148\
    77;v14669 v14814;v14664 v14864;v14653 v14871;v14677 v14768;v14664 v14846;v13579 v14019;v13499 \
    v13993;v13600 v14039;v13607 v14032;v13546 v14000;v13612 v14046;v14816 v15117;v14755 v14991;v14\
    791 v15079;v14784 v15105;v14699 v14930;v14803 v15004;v14798 v15036;v02757;v02647;v02723"

/-- The serialization and relabeling witnesses for row 065 from column 000. -/
noncomputable def Row065From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11080/EN.Certificate.ReplayG\
    luingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove256 v13899/EN.Certificate\
    .ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove558;v11087/EN.Cer\
    tificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove257 v1384\
    4/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove5\
    59;v11113/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.m\
    askMove257 v13931/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Pa\
    rt0004.maskMove559;v10328/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mask\
    Moves.Part0002.maskMove270 v11237/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806\
    c6e.MaskMoves.Part0004.maskMove571;v10295/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc\
    2abe0806c6e.MaskMoves.Part0002.maskMove270 v11217/EN.Certificate.ReplayGluingRows.Block324.Sha\
    redRowsc2abe0806c6e.MaskMoves.Part0004.maskMove571;v10375/EN.Certificate.ReplayGluingRows.Bloc\
    k324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove270 v11244/EN.Certificate.ReplayGluingR\
    ows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove571;v10341/EN.Certificate.Repla\
    yGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove271 v11224/EN.Certifica\
    te.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove572;v10382/EN.C\
    ertificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove270 v11\
    251/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMov\
    e571;v14669/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002\
    .maskMove279 v14877/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.\
    Part0004.maskMove576;v14669/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Ma\
    skMoves.Part0002.maskMove278 v14814/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe08\
    06c6e.MaskMoves.Part0004.maskMove575;v14664/EN.Certificate.ReplayGluingRows.Block324.SharedRow\
    sc2abe0806c6e.MaskMoves.Part0002.maskMove278 v14864/EN.Certificate.ReplayGluingRows.Block324.S\
    haredRowsc2abe0806c6e.MaskMoves.Part0004.maskMove575;v14653/EN.Certificate.ReplayGluingRows.Bl\
    ock324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove279 v14871/EN.Certificate.ReplayGluin\
    gRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove575;v14677/EN.Certificate.Rep\
    layGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove284 v14768/EN.Certifi\
    cate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove575;v14664/EN\
    .Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove279 v\
    14846/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskM\
    ove575;v13579/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part00\
    02.maskMove299 v14019/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMove\
    s.Part0004.maskMove595;v13499/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.\
    MaskMoves.Part0002.maskMove299 v13993/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe\
    0806c6e.MaskMoves.Part0004.maskMove595;v13600/EN.Certificate.ReplayGluingRows.Block324.SharedR\
    owsc2abe0806c6e.MaskMoves.Part0002.maskMove299 v14039/EN.Certificate.ReplayGluingRows.Block324\
    .SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove595;v13607/EN.Certificate.ReplayGluingRows.\
    Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove300 v14032/EN.Certificate.ReplayGlu\
    ingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove595;v13546/EN.Certificate.R\
    eplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove299 v14000/EN.Certi\
    ficate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove596;v13612/\
    EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove29\
    9 v14046/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.ma\
    skMove595;v14816/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0002.maskMove303 v15117/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0004.maskMove599;v14755/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0002.maskMove304 v14991/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0004.maskMove599;v14791/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0002.maskMove303 v15079/EN.Certificate.ReplayGluingRows.Block\
    324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove599;v14784/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove303 v15105/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove599;v14699/EN.Certificat\
    e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove303 v14930/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove599;v148\
    03/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove\
    304 v15004/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.\
    maskMove600;v14798/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0002.maskMove303 v15036/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
    kMoves.Part0004.maskMove599;v02757/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
    6c6e.MaskMoves.Part0000.maskMove30;v02647/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc\
    2abe0806c6e.MaskMoves.Part0000.maskMove30;v02723/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0000.maskMove30"

/-- The block column at an offset from column 000 in row 065. -/
noncomputable def Row065From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 065 from column 000. -/
abbrev Row065From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 65) (Row065From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row065From000Witnesses[j.val]?.getD []) (Row065From000[j.val]?.getD ([], [])).1 = true

theorem Row065From000Slice0Cell0 : Row065From000Claim (indexAfter (n := 95) 65 (indexFromSlice
    (0 : Fin ((30 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 65) (Row065From000Column (indexAfter
    (n := 95) 65 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template214
      (Row065From000Witnesses[(indexAfter (n := 95) 65 (indexFromSlice (0 : Fin ((30 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row065From000[(indexAfter (n := 95) 65 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row065From000Slice0Cell1 : Row065From000Claim (indexAfter (n := 95) 65 (indexFromSlice
    (0 : Fin ((30 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 65) (Row065From000Column (indexAfter
    (n := 95) 65 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template214
      (Row065From000Witnesses[(indexAfter (n := 95) 65 (indexFromSlice (0 : Fin ((30 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row065From000[(indexAfter (n := 95) 65 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row065From000Slice0Cell2 : Row065From000Claim (indexAfter (n := 95) 65 (indexFromSlice
    (0 : Fin ((30 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 65) (Row065From000Column (indexAfter
    (n := 95) 65 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template214
      (Row065From000Witnesses[(indexAfter (n := 95) 65 (indexFromSlice (0 : Fin ((30 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row065From000[(indexAfter (n := 95) 65 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row065From000Slice0Cell3 : Row065From000Claim (indexAfter (n := 95) 65 (indexFromSlice
    (0 : Fin ((30 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 65) (Row065From000Column (indexAfter
    (n := 95) 65 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template215
      (Row065From000Witnesses[(indexAfter (n := 95) 65 (indexFromSlice (0 : Fin ((30 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row065From000[(indexAfter (n := 95) 65 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row065From000Slice0Cell4 : Row065From000Claim (indexAfter (n := 95) 65 (indexFromSlice
    (0 : Fin ((30 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 65) (Row065From000Column (indexAfter
    (n := 95) 65 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template215
      (Row065From000Witnesses[(indexAfter (n := 95) 65 (indexFromSlice (0 : Fin ((30 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row065From000[(indexAfter (n := 95) 65 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row065From000Slice0Cell5 : Row065From000Claim (indexAfter (n := 95) 65 (indexFromSlice
    (0 : Fin ((30 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 65) (Row065From000Column (indexAfter
    (n := 95) 65 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template215
      (Row065From000Witnesses[(indexAfter (n := 95) 65 (indexFromSlice (0 : Fin ((30 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row065From000[(indexAfter (n := 95) 65 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row065From000Slice0Cell6 : Row065From000Claim (indexAfter (n := 95) 65 (indexFromSlice
    (0 : Fin ((30 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 65) (Row065From000Column (indexAfter
    (n := 95) 65 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template215
      (Row065From000Witnesses[(indexAfter (n := 95) 65 (indexFromSlice (0 : Fin ((30 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row065From000[(indexAfter (n := 95) 65 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row065From000Slice0Cell7 : Row065From000Claim (indexAfter (n := 95) 65 (indexFromSlice
    (0 : Fin ((30 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 65) (Row065From000Column (indexAfter
    (n := 95) 65 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template215
      (Row065From000Witnesses[(indexAfter (n := 95) 65 (indexFromSlice (0 : Fin ((30 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row065From000[(indexAfter (n := 95) 65 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row065From000Slice0Cell8 : Row065From000Claim (indexAfter (n := 95) 65 (indexFromSlice
    (0 : Fin ((30 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 65) (Row065From000Column (indexAfter
    (n := 95) 65 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template216
      (Row065From000Witnesses[(indexAfter (n := 95) 65 (indexFromSlice (0 : Fin ((30 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row065From000[(indexAfter (n := 95) 65 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row065From000Slice0Cell9 : Row065From000Claim (indexAfter (n := 95) 65 (indexFromSlice
    (0 : Fin ((30 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 65) (Row065From000Column (indexAfter
    (n := 95) 65 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template216
      (Row065From000Witnesses[(indexAfter (n := 95) 65 (indexFromSlice (0 : Fin ((30 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row065From000[(indexAfter (n := 95) 65 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row065From000Slice0Cell10 : Row065From000Claim (indexAfter (n := 95) 65 (indexFromSlice
    (0 : Fin ((30 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 65) (Row065From000Column (indexAfter
    (n := 95) 65 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template216
      (Row065From000Witnesses[(indexAfter (n := 95) 65 (indexFromSlice (0 : Fin ((30 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row065From000[(indexAfter (n := 95) 65 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row065From000Slice0Cell11 : Row065From000Claim (indexAfter (n := 95) 65 (indexFromSlice
    (0 : Fin ((30 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 65) (Row065From000Column (indexAfter
    (n := 95) 65 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template216
      (Row065From000Witnesses[(indexAfter (n := 95) 65 (indexFromSlice (0 : Fin ((30 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row065From000[(indexAfter (n := 95) 65 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row065From000Slice0Cell12 : Row065From000Claim (indexAfter (n := 95) 65 (indexFromSlice
    (0 : Fin ((30 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 65) (Row065From000Column (indexAfter
    (n := 95) 65 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template216
      (Row065From000Witnesses[(indexAfter (n := 95) 65 (indexFromSlice (0 : Fin ((30 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row065From000[(indexAfter (n := 95) 65 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row065From000Slice0Cell13 : Row065From000Claim (indexAfter (n := 95) 65 (indexFromSlice
    (0 : Fin ((30 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 65) (Row065From000Column (indexAfter
    (n := 95) 65 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template216
      (Row065From000Witnesses[(indexAfter (n := 95) 65 (indexFromSlice (0 : Fin ((30 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row065From000[(indexAfter (n := 95) 65 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row065From000Slice0Cell14 : Row065From000Claim (indexAfter (n := 95) 65 (indexFromSlice
    (0 : Fin ((30 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 65) (Row065From000Column (indexAfter
    (n := 95) 65 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template217
      (Row065From000Witnesses[(indexAfter (n := 95) 65 (indexFromSlice (0 : Fin ((30 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row065From000[(indexAfter (n := 95) 65 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row065From000Slice0Cell15 : Row065From000Claim (indexAfter (n := 95) 65 (indexFromSlice
    (0 : Fin ((30 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 65) (Row065From000Column (indexAfter
    (n := 95) 65 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template217
      (Row065From000Witnesses[(indexAfter (n := 95) 65 (indexFromSlice (0 : Fin ((30 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row065From000[(indexAfter (n := 95) 65 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row065From000Slice0 : ∀ j : Fin (indexSliceWidth 30 (0 : Fin ((30 + 15) / 16))),
    Row065From000Claim (indexAfter (n := 95) 65 (indexFromSlice (0 : Fin ((30 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row065From000Slice0Cell0
  · exact Row065From000Slice0Cell1
  · exact Row065From000Slice0Cell2
  · exact Row065From000Slice0Cell3
  · exact Row065From000Slice0Cell4
  · exact Row065From000Slice0Cell5
  · exact Row065From000Slice0Cell6
  · exact Row065From000Slice0Cell7
  · exact Row065From000Slice0Cell8
  · exact Row065From000Slice0Cell9
  · exact Row065From000Slice0Cell10
  · exact Row065From000Slice0Cell11
  · exact Row065From000Slice0Cell12
  · exact Row065From000Slice0Cell13
  · exact Row065From000Slice0Cell14
  · exact Row065From000Slice0Cell15

theorem Row065From000Slice1Cell0 : Row065From000Claim (indexAfter (n := 95) 65 (indexFromSlice
    (1 : Fin ((30 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 65) (Row065From000Column (indexAfter
    (n := 95) 65 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template217
      (Row065From000Witnesses[(indexAfter (n := 95) 65 (indexFromSlice (1 : Fin ((30 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row065From000[(indexAfter (n := 95) 65 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row065From000Slice1Cell1 : Row065From000Claim (indexAfter (n := 95) 65 (indexFromSlice
    (1 : Fin ((30 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 65) (Row065From000Column (indexAfter
    (n := 95) 65 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template217
      (Row065From000Witnesses[(indexAfter (n := 95) 65 (indexFromSlice (1 : Fin ((30 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row065From000[(indexAfter (n := 95) 65 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row065From000Slice1Cell2 : Row065From000Claim (indexAfter (n := 95) 65 (indexFromSlice
    (1 : Fin ((30 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 65) (Row065From000Column (indexAfter
    (n := 95) 65 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template217
      (Row065From000Witnesses[(indexAfter (n := 95) 65 (indexFromSlice (1 : Fin ((30 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row065From000[(indexAfter (n := 95) 65 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row065From000Slice1Cell3 : Row065From000Claim (indexAfter (n := 95) 65 (indexFromSlice
    (1 : Fin ((30 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 65) (Row065From000Column (indexAfter
    (n := 95) 65 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template217
      (Row065From000Witnesses[(indexAfter (n := 95) 65 (indexFromSlice (1 : Fin ((30 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row065From000[(indexAfter (n := 95) 65 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row065From000Slice1Cell4 : Row065From000Claim (indexAfter (n := 95) 65 (indexFromSlice
    (1 : Fin ((30 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 65) (Row065From000Column (indexAfter
    (n := 95) 65 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template218
      (Row065From000Witnesses[(indexAfter (n := 95) 65 (indexFromSlice (1 : Fin ((30 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row065From000[(indexAfter (n := 95) 65 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row065From000Slice1Cell5 : Row065From000Claim (indexAfter (n := 95) 65 (indexFromSlice
    (1 : Fin ((30 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 65) (Row065From000Column (indexAfter
    (n := 95) 65 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template218
      (Row065From000Witnesses[(indexAfter (n := 95) 65 (indexFromSlice (1 : Fin ((30 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row065From000[(indexAfter (n := 95) 65 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row065From000Slice1Cell6 : Row065From000Claim (indexAfter (n := 95) 65 (indexFromSlice
    (1 : Fin ((30 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 65) (Row065From000Column (indexAfter
    (n := 95) 65 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template218
      (Row065From000Witnesses[(indexAfter (n := 95) 65 (indexFromSlice (1 : Fin ((30 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row065From000[(indexAfter (n := 95) 65 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row065From000Slice1Cell7 : Row065From000Claim (indexAfter (n := 95) 65 (indexFromSlice
    (1 : Fin ((30 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 65) (Row065From000Column (indexAfter
    (n := 95) 65 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template218
      (Row065From000Witnesses[(indexAfter (n := 95) 65 (indexFromSlice (1 : Fin ((30 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row065From000[(indexAfter (n := 95) 65 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row065From000Slice1Cell8 : Row065From000Claim (indexAfter (n := 95) 65 (indexFromSlice
    (1 : Fin ((30 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 65) (Row065From000Column (indexAfter
    (n := 95) 65 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template218
      (Row065From000Witnesses[(indexAfter (n := 95) 65 (indexFromSlice (1 : Fin ((30 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row065From000[(indexAfter (n := 95) 65 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row065From000Slice1Cell9 : Row065From000Claim (indexAfter (n := 95) 65 (indexFromSlice
    (1 : Fin ((30 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 65) (Row065From000Column (indexAfter
    (n := 95) 65 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template218
      (Row065From000Witnesses[(indexAfter (n := 95) 65 (indexFromSlice (1 : Fin ((30 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row065From000[(indexAfter (n := 95) 65 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row065From000Slice1Cell10 : Row065From000Claim (indexAfter (n := 95) 65 (indexFromSlice
    (1 : Fin ((30 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 65) (Row065From000Column (indexAfter
    (n := 95) 65 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template218
      (Row065From000Witnesses[(indexAfter (n := 95) 65 (indexFromSlice (1 : Fin ((30 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row065From000[(indexAfter (n := 95) 65 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row065From000Slice1Cell11 : Row065From000Claim (indexAfter (n := 95) 65 (indexFromSlice
    (1 : Fin ((30 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 65) (Row065From000Column (indexAfter
    (n := 95) 65 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template219
      (Row065From000Witnesses[(indexAfter (n := 95) 65 (indexFromSlice (1 : Fin ((30 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row065From000[(indexAfter (n := 95) 65 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row065From000Slice1Cell12 : Row065From000Claim (indexAfter (n := 95) 65 (indexFromSlice
    (1 : Fin ((30 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 65) (Row065From000Column (indexAfter
    (n := 95) 65 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template219
      (Row065From000Witnesses[(indexAfter (n := 95) 65 (indexFromSlice (1 : Fin ((30 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row065From000[(indexAfter (n := 95) 65 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row065From000Slice1Cell13 : Row065From000Claim (indexAfter (n := 95) 65 (indexFromSlice
    (1 : Fin ((30 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 65) (Row065From000Column (indexAfter
    (n := 95) 65 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template219
      (Row065From000Witnesses[(indexAfter (n := 95) 65 (indexFromSlice (1 : Fin ((30 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row065From000[(indexAfter (n := 95) 65 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row065From000Slice1 : ∀ j : Fin (indexSliceWidth 30 (1 : Fin ((30 + 15) / 16))),
    Row065From000Claim (indexAfter (n := 95) 65 (indexFromSlice (1 : Fin ((30 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row065From000Slice1Cell0
  · exact Row065From000Slice1Cell1
  · exact Row065From000Slice1Cell2
  · exact Row065From000Slice1Cell3
  · exact Row065From000Slice1Cell4
  · exact Row065From000Slice1Cell5
  · exact Row065From000Slice1Cell6
  · exact Row065From000Slice1Cell7
  · exact Row065From000Slice1Cell8
  · exact Row065From000Slice1Cell9
  · exact Row065From000Slice1Cell10
  · exact Row065From000Slice1Cell11
  · exact Row065From000Slice1Cell12
  · exact Row065From000Slice1Cell13

theorem Row065From000Tail : ∀ j : Fin 30, Row065From000Claim (indexAfter (n := 95) 65 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row065From000Slice0
  · exact Row065From000Slice1

theorem Row065From000Check : ∀ j : Fin 95, 65 ≤ j.val + 0 → Row065From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 65) Row065From000Tail j hupper


theorem Row065From000OK (j : Fin 95) (hupper : 65 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 65).val] = some F ∧
      decodeFlag root block.flags[(Row065From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row065From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row065From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block324.Rows064From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block324.Rows064From000

open EN.Certificate.ReplayGluingRows.Block324
    EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e



/-- The pattern keys and flag relabelings for row 066 starting at column 000. -/
noncomputable def Row066From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11126 v13837;v11168 v13893;\
    v10342 v11150;v10294 v11136;v10388 v11157;v10327 v11143;v10393 v11164;v14676 v14767;v14668 v14\
    753;v14663 v14760;v14657 v14774;v14667 v14742;v14671 v14746;v13492 v13868;v13480 v13854;v1350\
    6 v13882;v13499 v13875;v13485 v13861;v13513 v13889;v14770 v15066;v14743 v14977;v14738 v15053;v\
    14731 v15060;v14692 v14916;v14756 v14976;v14749 v15023;v02610;v02571;v02592"

/-- The serialization and relabeling witnesses for row 066 from column 000. -/
noncomputable def Row066From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11126/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove256 v13837/EN.Certificat\
    e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove558;v11168/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove256 v138\
    93/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove\
    558;v10342/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.\
    maskMove270 v11150/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0004.maskMove571;v10294/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
    kMoves.Part0002.maskMove271 v11136/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
    6c6e.MaskMoves.Part0004.maskMove571;v10388/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
    c2abe0806c6e.MaskMoves.Part0002.maskMove271 v11157/EN.Certificate.ReplayGluingRows.Block324.Sh\
    aredRowsc2abe0806c6e.MaskMoves.Part0004.maskMove571;v10327/EN.Certificate.ReplayGluingRows.Blo\
    ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove271 v11143/EN.Certificate.ReplayGluing\
    Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove571;v10393/EN.Certificate.Repl\
    ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove271 v11164/EN.Certific\
    ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove571;v14676/EN.\
    Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove285 v1\
    4767/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMo\
    ve576;v14668/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
    2.maskMove282 v14753/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
    .Part0004.maskMove576;v14663/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
    askMoves.Part0002.maskMove280 v14760/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0004.maskMove576;v14657/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
    wsc2abe0806c6e.MaskMoves.Part0002.maskMove280 v14774/EN.Certificate.ReplayGluingRows.Block324.\
    SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove576;v14667/EN.Certificate.ReplayGluingRows.B\
    lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove285 v14742/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove576;v14671/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove285 v14746/EN.Certif\
    icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove576;v13492/E\
    N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove300 \
    v13868/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.mask\
    Move595;v13480/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
    002.maskMove300 v13854/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
    es.Part0004.maskMove595;v13506/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
    .MaskMoves.Part0002.maskMove300 v13882/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
    e0806c6e.MaskMoves.Part0004.maskMove595;v13499/EN.Certificate.ReplayGluingRows.Block324.Shared\
    Rowsc2abe0806c6e.MaskMoves.Part0002.maskMove300 v13875/EN.Certificate.ReplayGluingRows.Block32\
    4.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove595;v13485/EN.Certificate.ReplayGluingRows\
    .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove300 v13861/EN.Certificate.ReplayGl\
    uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove595;v13513/EN.Certificate.\
    ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove300 v13889/EN.Cert\
    ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove595;v14770\
    /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove30\
    3 v15066/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.ma\
    skMove600;v14743/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0002.maskMove304 v14977/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0004.maskMove599;v14738/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0002.maskMove303 v15053/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0004.maskMove599;v14731/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0002.maskMove303 v15060/EN.Certificate.ReplayGluingRows.Block\
    324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove599;v14692/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove303 v14916/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove599;v14756/EN.Certificat\
    e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove303 v14976/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove600;v147\
    49/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove\
    303 v15023/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.\
    maskMove600;v02610/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0000.maskMove31;v02571/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mask\
    Moves.Part0000.maskMove30;v02592/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0000.maskMove30"

/-- The block column at an offset from column 000 in row 066. -/
noncomputable def Row066From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 066 from column 000. -/
abbrev Row066From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 66) (Row066From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row066From000Witnesses[j.val]?.getD []) (Row066From000[j.val]?.getD ([], [])).1 = true

theorem Row066From000Slice0Cell0 : Row066From000Claim (indexAfter (n := 95) 66 (indexFromSlice
    (0 : Fin ((29 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 66) (Row066From000Column (indexAfter
    (n := 95) 66 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template214
      (Row066From000Witnesses[(indexAfter (n := 95) 66 (indexFromSlice (0 : Fin ((29 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row066From000[(indexAfter (n := 95) 66 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row066From000Slice0Cell1 : Row066From000Claim (indexAfter (n := 95) 66 (indexFromSlice
    (0 : Fin ((29 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 66) (Row066From000Column (indexAfter
    (n := 95) 66 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template214
      (Row066From000Witnesses[(indexAfter (n := 95) 66 (indexFromSlice (0 : Fin ((29 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row066From000[(indexAfter (n := 95) 66 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row066From000Slice0Cell2 : Row066From000Claim (indexAfter (n := 95) 66 (indexFromSlice
    (0 : Fin ((29 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 66) (Row066From000Column (indexAfter
    (n := 95) 66 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template215
      (Row066From000Witnesses[(indexAfter (n := 95) 66 (indexFromSlice (0 : Fin ((29 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row066From000[(indexAfter (n := 95) 66 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row066From000Slice0Cell3 : Row066From000Claim (indexAfter (n := 95) 66 (indexFromSlice
    (0 : Fin ((29 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 66) (Row066From000Column (indexAfter
    (n := 95) 66 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template215
      (Row066From000Witnesses[(indexAfter (n := 95) 66 (indexFromSlice (0 : Fin ((29 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row066From000[(indexAfter (n := 95) 66 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row066From000Slice0Cell4 : Row066From000Claim (indexAfter (n := 95) 66 (indexFromSlice
    (0 : Fin ((29 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 66) (Row066From000Column (indexAfter
    (n := 95) 66 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template215
      (Row066From000Witnesses[(indexAfter (n := 95) 66 (indexFromSlice (0 : Fin ((29 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row066From000[(indexAfter (n := 95) 66 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row066From000Slice0Cell5 : Row066From000Claim (indexAfter (n := 95) 66 (indexFromSlice
    (0 : Fin ((29 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 66) (Row066From000Column (indexAfter
    (n := 95) 66 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template215
      (Row066From000Witnesses[(indexAfter (n := 95) 66 (indexFromSlice (0 : Fin ((29 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row066From000[(indexAfter (n := 95) 66 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row066From000Slice0Cell6 : Row066From000Claim (indexAfter (n := 95) 66 (indexFromSlice
    (0 : Fin ((29 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 66) (Row066From000Column (indexAfter
    (n := 95) 66 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template215
      (Row066From000Witnesses[(indexAfter (n := 95) 66 (indexFromSlice (0 : Fin ((29 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row066From000[(indexAfter (n := 95) 66 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row066From000Slice0Cell7 : Row066From000Claim (indexAfter (n := 95) 66 (indexFromSlice
    (0 : Fin ((29 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 66) (Row066From000Column (indexAfter
    (n := 95) 66 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template216
      (Row066From000Witnesses[(indexAfter (n := 95) 66 (indexFromSlice (0 : Fin ((29 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row066From000[(indexAfter (n := 95) 66 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row066From000Slice0Cell8 : Row066From000Claim (indexAfter (n := 95) 66 (indexFromSlice
    (0 : Fin ((29 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 66) (Row066From000Column (indexAfter
    (n := 95) 66 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template216
      (Row066From000Witnesses[(indexAfter (n := 95) 66 (indexFromSlice (0 : Fin ((29 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row066From000[(indexAfter (n := 95) 66 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row066From000Slice0Cell9 : Row066From000Claim (indexAfter (n := 95) 66 (indexFromSlice
    (0 : Fin ((29 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 66) (Row066From000Column (indexAfter
    (n := 95) 66 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template216
      (Row066From000Witnesses[(indexAfter (n := 95) 66 (indexFromSlice (0 : Fin ((29 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row066From000[(indexAfter (n := 95) 66 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row066From000Slice0Cell10 : Row066From000Claim (indexAfter (n := 95) 66 (indexFromSlice
    (0 : Fin ((29 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 66) (Row066From000Column (indexAfter
    (n := 95) 66 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template216
      (Row066From000Witnesses[(indexAfter (n := 95) 66 (indexFromSlice (0 : Fin ((29 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row066From000[(indexAfter (n := 95) 66 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row066From000Slice0Cell11 : Row066From000Claim (indexAfter (n := 95) 66 (indexFromSlice
    (0 : Fin ((29 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 66) (Row066From000Column (indexAfter
    (n := 95) 66 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template216
      (Row066From000Witnesses[(indexAfter (n := 95) 66 (indexFromSlice (0 : Fin ((29 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row066From000[(indexAfter (n := 95) 66 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row066From000Slice0Cell12 : Row066From000Claim (indexAfter (n := 95) 66 (indexFromSlice
    (0 : Fin ((29 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 66) (Row066From000Column (indexAfter
    (n := 95) 66 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template216
      (Row066From000Witnesses[(indexAfter (n := 95) 66 (indexFromSlice (0 : Fin ((29 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row066From000[(indexAfter (n := 95) 66 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row066From000Slice0Cell13 : Row066From000Claim (indexAfter (n := 95) 66 (indexFromSlice
    (0 : Fin ((29 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 66) (Row066From000Column (indexAfter
    (n := 95) 66 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template217
      (Row066From000Witnesses[(indexAfter (n := 95) 66 (indexFromSlice (0 : Fin ((29 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row066From000[(indexAfter (n := 95) 66 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row066From000Slice0Cell14 : Row066From000Claim (indexAfter (n := 95) 66 (indexFromSlice
    (0 : Fin ((29 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 66) (Row066From000Column (indexAfter
    (n := 95) 66 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template217
      (Row066From000Witnesses[(indexAfter (n := 95) 66 (indexFromSlice (0 : Fin ((29 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row066From000[(indexAfter (n := 95) 66 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row066From000Slice0Cell15 : Row066From000Claim (indexAfter (n := 95) 66 (indexFromSlice
    (0 : Fin ((29 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 66) (Row066From000Column (indexAfter
    (n := 95) 66 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template217
      (Row066From000Witnesses[(indexAfter (n := 95) 66 (indexFromSlice (0 : Fin ((29 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row066From000[(indexAfter (n := 95) 66 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row066From000Slice0 : ∀ j : Fin (indexSliceWidth 29 (0 : Fin ((29 + 15) / 16))),
    Row066From000Claim (indexAfter (n := 95) 66 (indexFromSlice (0 : Fin ((29 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row066From000Slice0Cell0
  · exact Row066From000Slice0Cell1
  · exact Row066From000Slice0Cell2
  · exact Row066From000Slice0Cell3
  · exact Row066From000Slice0Cell4
  · exact Row066From000Slice0Cell5
  · exact Row066From000Slice0Cell6
  · exact Row066From000Slice0Cell7
  · exact Row066From000Slice0Cell8
  · exact Row066From000Slice0Cell9
  · exact Row066From000Slice0Cell10
  · exact Row066From000Slice0Cell11
  · exact Row066From000Slice0Cell12
  · exact Row066From000Slice0Cell13
  · exact Row066From000Slice0Cell14
  · exact Row066From000Slice0Cell15

theorem Row066From000Slice1Cell0 : Row066From000Claim (indexAfter (n := 95) 66 (indexFromSlice
    (1 : Fin ((29 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 66) (Row066From000Column (indexAfter
    (n := 95) 66 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template217
      (Row066From000Witnesses[(indexAfter (n := 95) 66 (indexFromSlice (1 : Fin ((29 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row066From000[(indexAfter (n := 95) 66 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row066From000Slice1Cell1 : Row066From000Claim (indexAfter (n := 95) 66 (indexFromSlice
    (1 : Fin ((29 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 66) (Row066From000Column (indexAfter
    (n := 95) 66 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template217
      (Row066From000Witnesses[(indexAfter (n := 95) 66 (indexFromSlice (1 : Fin ((29 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row066From000[(indexAfter (n := 95) 66 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row066From000Slice1Cell2 : Row066From000Claim (indexAfter (n := 95) 66 (indexFromSlice
    (1 : Fin ((29 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 66) (Row066From000Column (indexAfter
    (n := 95) 66 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template217
      (Row066From000Witnesses[(indexAfter (n := 95) 66 (indexFromSlice (1 : Fin ((29 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row066From000[(indexAfter (n := 95) 66 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row066From000Slice1Cell3 : Row066From000Claim (indexAfter (n := 95) 66 (indexFromSlice
    (1 : Fin ((29 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 66) (Row066From000Column (indexAfter
    (n := 95) 66 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template218
      (Row066From000Witnesses[(indexAfter (n := 95) 66 (indexFromSlice (1 : Fin ((29 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row066From000[(indexAfter (n := 95) 66 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row066From000Slice1Cell4 : Row066From000Claim (indexAfter (n := 95) 66 (indexFromSlice
    (1 : Fin ((29 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 66) (Row066From000Column (indexAfter
    (n := 95) 66 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template218
      (Row066From000Witnesses[(indexAfter (n := 95) 66 (indexFromSlice (1 : Fin ((29 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row066From000[(indexAfter (n := 95) 66 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row066From000Slice1Cell5 : Row066From000Claim (indexAfter (n := 95) 66 (indexFromSlice
    (1 : Fin ((29 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 66) (Row066From000Column (indexAfter
    (n := 95) 66 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template218
      (Row066From000Witnesses[(indexAfter (n := 95) 66 (indexFromSlice (1 : Fin ((29 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row066From000[(indexAfter (n := 95) 66 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row066From000Slice1Cell6 : Row066From000Claim (indexAfter (n := 95) 66 (indexFromSlice
    (1 : Fin ((29 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 66) (Row066From000Column (indexAfter
    (n := 95) 66 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template218
      (Row066From000Witnesses[(indexAfter (n := 95) 66 (indexFromSlice (1 : Fin ((29 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row066From000[(indexAfter (n := 95) 66 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row066From000Slice1Cell7 : Row066From000Claim (indexAfter (n := 95) 66 (indexFromSlice
    (1 : Fin ((29 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 66) (Row066From000Column (indexAfter
    (n := 95) 66 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template218
      (Row066From000Witnesses[(indexAfter (n := 95) 66 (indexFromSlice (1 : Fin ((29 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row066From000[(indexAfter (n := 95) 66 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row066From000Slice1Cell8 : Row066From000Claim (indexAfter (n := 95) 66 (indexFromSlice
    (1 : Fin ((29 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 66) (Row066From000Column (indexAfter
    (n := 95) 66 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template218
      (Row066From000Witnesses[(indexAfter (n := 95) 66 (indexFromSlice (1 : Fin ((29 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row066From000[(indexAfter (n := 95) 66 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row066From000Slice1Cell9 : Row066From000Claim (indexAfter (n := 95) 66 (indexFromSlice
    (1 : Fin ((29 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 66) (Row066From000Column (indexAfter
    (n := 95) 66 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template218
      (Row066From000Witnesses[(indexAfter (n := 95) 66 (indexFromSlice (1 : Fin ((29 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row066From000[(indexAfter (n := 95) 66 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row066From000Slice1Cell10 : Row066From000Claim (indexAfter (n := 95) 66 (indexFromSlice
    (1 : Fin ((29 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 66) (Row066From000Column (indexAfter
    (n := 95) 66 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template219
      (Row066From000Witnesses[(indexAfter (n := 95) 66 (indexFromSlice (1 : Fin ((29 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row066From000[(indexAfter (n := 95) 66 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row066From000Slice1Cell11 : Row066From000Claim (indexAfter (n := 95) 66 (indexFromSlice
    (1 : Fin ((29 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 66) (Row066From000Column (indexAfter
    (n := 95) 66 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template219
      (Row066From000Witnesses[(indexAfter (n := 95) 66 (indexFromSlice (1 : Fin ((29 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row066From000[(indexAfter (n := 95) 66 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row066From000Slice1Cell12 : Row066From000Claim (indexAfter (n := 95) 66 (indexFromSlice
    (1 : Fin ((29 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 66) (Row066From000Column (indexAfter
    (n := 95) 66 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template219
      (Row066From000Witnesses[(indexAfter (n := 95) 66 (indexFromSlice (1 : Fin ((29 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row066From000[(indexAfter (n := 95) 66 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row066From000Slice1 : ∀ j : Fin (indexSliceWidth 29 (1 : Fin ((29 + 15) / 16))),
    Row066From000Claim (indexAfter (n := 95) 66 (indexFromSlice (1 : Fin ((29 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row066From000Slice1Cell0
  · exact Row066From000Slice1Cell1
  · exact Row066From000Slice1Cell2
  · exact Row066From000Slice1Cell3
  · exact Row066From000Slice1Cell4
  · exact Row066From000Slice1Cell5
  · exact Row066From000Slice1Cell6
  · exact Row066From000Slice1Cell7
  · exact Row066From000Slice1Cell8
  · exact Row066From000Slice1Cell9
  · exact Row066From000Slice1Cell10
  · exact Row066From000Slice1Cell11
  · exact Row066From000Slice1Cell12

theorem Row066From000Tail : ∀ j : Fin 29, Row066From000Claim (indexAfter (n := 95) 66 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row066From000Slice0
  · exact Row066From000Slice1

theorem Row066From000Check : ∀ j : Fin 95, 66 ≤ j.val + 0 → Row066From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 66) Row066From000Tail j hupper


theorem Row066From000OK (j : Fin 95) (hupper : 66 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 66).val] = some F ∧
      decodeFlag root block.flags[(Row066From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row066From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row066From000Check j hupper)



/-- The pattern keys and flag relabelings for row 067 starting at column 000. -/
noncomputable def Row067From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11254 v14049;v10321 v\
      11103;v10289 v11096;v10361 v11109;v10320 v11096;v10368 v11109;v14668 v14813;v14676 v1480\
      2;v14671 v14806;v14657 v14820;v14667 v14754;v14663 v14795;v13539 v13915;v13485 v13908;v1\
      3553 v13927;v13546 v13921;v13534 v13908;v13560 v13927;v14878 v15116;v14769 v15005;v1485\
      5 v15091;v14823 v15111;v14716 v14944;v14815 v14990;v14847 v15035;v02754;v02681;v02741"

/-- The serialization and relabeling witnesses for row 067 from column 000. -/
noncomputable def Row067From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11254/EN.Certificate.Repla\
    yGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove256 v14049/EN.Certifica\
    te.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove558;v10321/EN.C\
    ertificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove270 v11\
    103/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMov\
    e571;v10289/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002\
    .maskMove271 v11096/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.\
    Part0004.maskMove571;v10361/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Ma\
    skMoves.Part0002.maskMove270 v11109/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe08\
    06c6e.MaskMoves.Part0004.maskMove571;v10320/EN.Certificate.ReplayGluingRows.Block324.SharedRow\
    sc2abe0806c6e.MaskMoves.Part0002.maskMove271 v11096/EN.Certificate.ReplayGluingRows.Block324.S\
    haredRowsc2abe0806c6e.MaskMoves.Part0004.maskMove572;v10368/EN.Certificate.ReplayGluingRows.Bl\
    ock324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove270 v11109/EN.Certificate.ReplayGluin\
    gRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove572;v14668/EN.Certificate.Rep\
    layGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove283 v14813/EN.Certifi\
    cate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove576;v14676/EN\
    .Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove286 v\
    14802/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskM\
    ove576;v14671/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part00\
    02.maskMove286 v14806/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMove\
    s.Part0004.maskMove576;v14657/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.\
    MaskMoves.Part0002.maskMove281 v14820/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe\
    0806c6e.MaskMoves.Part0004.maskMove576;v14667/EN.Certificate.ReplayGluingRows.Block324.SharedR\
    owsc2abe0806c6e.MaskMoves.Part0002.maskMove286 v14754/EN.Certificate.ReplayGluingRows.Block324\
    .SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove575;v14663/EN.Certificate.ReplayGluingRows.\
    Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove281 v14795/EN.Certificate.ReplayGlu\
    ingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove576;v13539/EN.Certificate.R\
    eplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove300 v13915/EN.Certi\
    ficate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove595;v13485/\
    EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove29\
    9 v13908/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.ma\
    skMove595;v13553/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0002.maskMove300 v13927/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0004.maskMove595;v13546/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0002.maskMove300 v13921/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0004.maskMove595;v13534/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0002.maskMove300 v13908/EN.Certificate.ReplayGluingRows.Block\
    324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove596;v13560/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove300 v13927/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove596;v14878/EN.Certificat\
    e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove304 v15116/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove600;v147\
    69/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove\
    304 v15005/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.\
    maskMove599;v14855/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0002.maskMove303 v15091/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
    kMoves.Part0004.maskMove599;v14823/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
    6c6e.MaskMoves.Part0002.maskMove303 v15111/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
    c2abe0806c6e.MaskMoves.Part0004.maskMove600;v14716/EN.Certificate.ReplayGluingRows.Block324.Sh\
    aredRowsc2abe0806c6e.MaskMoves.Part0002.maskMove304 v14944/EN.Certificate.ReplayGluingRows.Blo\
    ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove599;v14815/EN.Certificate.ReplayGluing\
    Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove304 v14990/EN.Certificate.Repl\
    ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove600;v14847/EN.Certific\
    ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove304 v15035/EN.\
    Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove600;v0\
    2754/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMo\
    ve31;v02681/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000\
    .maskMove30;v02741/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0000.maskMove31"

/-- The block column at an offset from column 000 in row 067. -/
noncomputable def Row067From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 067 from column 000. -/
abbrev Row067From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 67) (Row067From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row067From000Witnesses[j.val]?.getD []) (Row067From000[j.val]?.getD ([], [])).1 = true

theorem Row067From000Slice0Cell0 : Row067From000Claim (indexAfter (n := 95) 67 (indexFromSlice
    (0 : Fin ((28 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 67) (Row067From000Column (indexAfter
    (n := 95) 67 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template214
      (Row067From000Witnesses[(indexAfter (n := 95) 67 (indexFromSlice (0 : Fin ((28 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row067From000[(indexAfter (n := 95) 67 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row067From000Slice0Cell1 : Row067From000Claim (indexAfter (n := 95) 67 (indexFromSlice
    (0 : Fin ((28 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 67) (Row067From000Column (indexAfter
    (n := 95) 67 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template215
      (Row067From000Witnesses[(indexAfter (n := 95) 67 (indexFromSlice (0 : Fin ((28 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row067From000[(indexAfter (n := 95) 67 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row067From000Slice0Cell2 : Row067From000Claim (indexAfter (n := 95) 67 (indexFromSlice
    (0 : Fin ((28 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 67) (Row067From000Column (indexAfter
    (n := 95) 67 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template215
      (Row067From000Witnesses[(indexAfter (n := 95) 67 (indexFromSlice (0 : Fin ((28 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row067From000[(indexAfter (n := 95) 67 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row067From000Slice0Cell3 : Row067From000Claim (indexAfter (n := 95) 67 (indexFromSlice
    (0 : Fin ((28 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 67) (Row067From000Column (indexAfter
    (n := 95) 67 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template215
      (Row067From000Witnesses[(indexAfter (n := 95) 67 (indexFromSlice (0 : Fin ((28 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row067From000[(indexAfter (n := 95) 67 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row067From000Slice0Cell4 : Row067From000Claim (indexAfter (n := 95) 67 (indexFromSlice
    (0 : Fin ((28 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 67) (Row067From000Column (indexAfter
    (n := 95) 67 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template215
      (Row067From000Witnesses[(indexAfter (n := 95) 67 (indexFromSlice (0 : Fin ((28 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row067From000[(indexAfter (n := 95) 67 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row067From000Slice0Cell5 : Row067From000Claim (indexAfter (n := 95) 67 (indexFromSlice
    (0 : Fin ((28 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 67) (Row067From000Column (indexAfter
    (n := 95) 67 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template215
      (Row067From000Witnesses[(indexAfter (n := 95) 67 (indexFromSlice (0 : Fin ((28 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row067From000[(indexAfter (n := 95) 67 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row067From000Slice0Cell6 : Row067From000Claim (indexAfter (n := 95) 67 (indexFromSlice
    (0 : Fin ((28 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 67) (Row067From000Column (indexAfter
    (n := 95) 67 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template216
      (Row067From000Witnesses[(indexAfter (n := 95) 67 (indexFromSlice (0 : Fin ((28 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row067From000[(indexAfter (n := 95) 67 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row067From000Slice0Cell7 : Row067From000Claim (indexAfter (n := 95) 67 (indexFromSlice
    (0 : Fin ((28 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 67) (Row067From000Column (indexAfter
    (n := 95) 67 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template216
      (Row067From000Witnesses[(indexAfter (n := 95) 67 (indexFromSlice (0 : Fin ((28 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row067From000[(indexAfter (n := 95) 67 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row067From000Slice0Cell8 : Row067From000Claim (indexAfter (n := 95) 67 (indexFromSlice
    (0 : Fin ((28 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 67) (Row067From000Column (indexAfter
    (n := 95) 67 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template216
      (Row067From000Witnesses[(indexAfter (n := 95) 67 (indexFromSlice (0 : Fin ((28 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row067From000[(indexAfter (n := 95) 67 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row067From000Slice0Cell9 : Row067From000Claim (indexAfter (n := 95) 67 (indexFromSlice
    (0 : Fin ((28 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 67) (Row067From000Column (indexAfter
    (n := 95) 67 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template216
      (Row067From000Witnesses[(indexAfter (n := 95) 67 (indexFromSlice (0 : Fin ((28 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row067From000[(indexAfter (n := 95) 67 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row067From000Slice0Cell10 : Row067From000Claim (indexAfter (n := 95) 67 (indexFromSlice
    (0 : Fin ((28 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 67) (Row067From000Column (indexAfter
    (n := 95) 67 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template216
      (Row067From000Witnesses[(indexAfter (n := 95) 67 (indexFromSlice (0 : Fin ((28 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row067From000[(indexAfter (n := 95) 67 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row067From000Slice0Cell11 : Row067From000Claim (indexAfter (n := 95) 67 (indexFromSlice
    (0 : Fin ((28 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 67) (Row067From000Column (indexAfter
    (n := 95) 67 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template216
      (Row067From000Witnesses[(indexAfter (n := 95) 67 (indexFromSlice (0 : Fin ((28 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row067From000[(indexAfter (n := 95) 67 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row067From000Slice0Cell12 : Row067From000Claim (indexAfter (n := 95) 67 (indexFromSlice
    (0 : Fin ((28 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 67) (Row067From000Column (indexAfter
    (n := 95) 67 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template217
      (Row067From000Witnesses[(indexAfter (n := 95) 67 (indexFromSlice (0 : Fin ((28 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row067From000[(indexAfter (n := 95) 67 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row067From000Slice0Cell13 : Row067From000Claim (indexAfter (n := 95) 67 (indexFromSlice
    (0 : Fin ((28 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 67) (Row067From000Column (indexAfter
    (n := 95) 67 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template217
      (Row067From000Witnesses[(indexAfter (n := 95) 67 (indexFromSlice (0 : Fin ((28 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row067From000[(indexAfter (n := 95) 67 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row067From000Slice0Cell14 : Row067From000Claim (indexAfter (n := 95) 67 (indexFromSlice
    (0 : Fin ((28 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 67) (Row067From000Column (indexAfter
    (n := 95) 67 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template217
      (Row067From000Witnesses[(indexAfter (n := 95) 67 (indexFromSlice (0 : Fin ((28 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row067From000[(indexAfter (n := 95) 67 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row067From000Slice0Cell15 : Row067From000Claim (indexAfter (n := 95) 67 (indexFromSlice
    (0 : Fin ((28 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 67) (Row067From000Column (indexAfter
    (n := 95) 67 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template217
      (Row067From000Witnesses[(indexAfter (n := 95) 67 (indexFromSlice (0 : Fin ((28 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row067From000[(indexAfter (n := 95) 67 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row067From000Slice0 : ∀ j : Fin (indexSliceWidth 28 (0 : Fin ((28 + 15) / 16))),
    Row067From000Claim (indexAfter (n := 95) 67 (indexFromSlice (0 : Fin ((28 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row067From000Slice0Cell0
  · exact Row067From000Slice0Cell1
  · exact Row067From000Slice0Cell2
  · exact Row067From000Slice0Cell3
  · exact Row067From000Slice0Cell4
  · exact Row067From000Slice0Cell5
  · exact Row067From000Slice0Cell6
  · exact Row067From000Slice0Cell7
  · exact Row067From000Slice0Cell8
  · exact Row067From000Slice0Cell9
  · exact Row067From000Slice0Cell10
  · exact Row067From000Slice0Cell11
  · exact Row067From000Slice0Cell12
  · exact Row067From000Slice0Cell13
  · exact Row067From000Slice0Cell14
  · exact Row067From000Slice0Cell15

theorem Row067From000Slice1Cell0 : Row067From000Claim (indexAfter (n := 95) 67 (indexFromSlice
    (1 : Fin ((28 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 67) (Row067From000Column (indexAfter
    (n := 95) 67 (indexFromSlice (1 : Fin ((28 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template217
      (Row067From000Witnesses[(indexAfter (n := 95) 67 (indexFromSlice (1 : Fin ((28 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row067From000[(indexAfter (n := 95) 67 (indexFromSlice (1 : Fin ((28 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row067From000Slice1Cell1 : Row067From000Claim (indexAfter (n := 95) 67 (indexFromSlice
    (1 : Fin ((28 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 67) (Row067From000Column (indexAfter
    (n := 95) 67 (indexFromSlice (1 : Fin ((28 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template217
      (Row067From000Witnesses[(indexAfter (n := 95) 67 (indexFromSlice (1 : Fin ((28 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row067From000[(indexAfter (n := 95) 67 (indexFromSlice (1 : Fin ((28 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row067From000Slice1Cell2 : Row067From000Claim (indexAfter (n := 95) 67 (indexFromSlice
    (1 : Fin ((28 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 67) (Row067From000Column (indexAfter
    (n := 95) 67 (indexFromSlice (1 : Fin ((28 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template218
      (Row067From000Witnesses[(indexAfter (n := 95) 67 (indexFromSlice (1 : Fin ((28 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row067From000[(indexAfter (n := 95) 67 (indexFromSlice (1 : Fin ((28 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row067From000Slice1Cell3 : Row067From000Claim (indexAfter (n := 95) 67 (indexFromSlice
    (1 : Fin ((28 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 67) (Row067From000Column (indexAfter
    (n := 95) 67 (indexFromSlice (1 : Fin ((28 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template218
      (Row067From000Witnesses[(indexAfter (n := 95) 67 (indexFromSlice (1 : Fin ((28 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row067From000[(indexAfter (n := 95) 67 (indexFromSlice (1 : Fin ((28 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row067From000Slice1Cell4 : Row067From000Claim (indexAfter (n := 95) 67 (indexFromSlice
    (1 : Fin ((28 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 67) (Row067From000Column (indexAfter
    (n := 95) 67 (indexFromSlice (1 : Fin ((28 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template218
      (Row067From000Witnesses[(indexAfter (n := 95) 67 (indexFromSlice (1 : Fin ((28 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row067From000[(indexAfter (n := 95) 67 (indexFromSlice (1 : Fin ((28 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row067From000Slice1Cell5 : Row067From000Claim (indexAfter (n := 95) 67 (indexFromSlice
    (1 : Fin ((28 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 67) (Row067From000Column (indexAfter
    (n := 95) 67 (indexFromSlice (1 : Fin ((28 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template218
      (Row067From000Witnesses[(indexAfter (n := 95) 67 (indexFromSlice (1 : Fin ((28 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row067From000[(indexAfter (n := 95) 67 (indexFromSlice (1 : Fin ((28 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row067From000Slice1Cell6 : Row067From000Claim (indexAfter (n := 95) 67 (indexFromSlice
    (1 : Fin ((28 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 67) (Row067From000Column (indexAfter
    (n := 95) 67 (indexFromSlice (1 : Fin ((28 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template218
      (Row067From000Witnesses[(indexAfter (n := 95) 67 (indexFromSlice (1 : Fin ((28 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row067From000[(indexAfter (n := 95) 67 (indexFromSlice (1 : Fin ((28 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row067From000Slice1Cell7 : Row067From000Claim (indexAfter (n := 95) 67 (indexFromSlice
    (1 : Fin ((28 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 67) (Row067From000Column (indexAfter
    (n := 95) 67 (indexFromSlice (1 : Fin ((28 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template218
      (Row067From000Witnesses[(indexAfter (n := 95) 67 (indexFromSlice (1 : Fin ((28 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row067From000[(indexAfter (n := 95) 67 (indexFromSlice (1 : Fin ((28 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row067From000Slice1Cell8 : Row067From000Claim (indexAfter (n := 95) 67 (indexFromSlice
    (1 : Fin ((28 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 67) (Row067From000Column (indexAfter
    (n := 95) 67 (indexFromSlice (1 : Fin ((28 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template218
      (Row067From000Witnesses[(indexAfter (n := 95) 67 (indexFromSlice (1 : Fin ((28 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row067From000[(indexAfter (n := 95) 67 (indexFromSlice (1 : Fin ((28 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row067From000Slice1Cell9 : Row067From000Claim (indexAfter (n := 95) 67 (indexFromSlice
    (1 : Fin ((28 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 67) (Row067From000Column (indexAfter
    (n := 95) 67 (indexFromSlice (1 : Fin ((28 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template219
      (Row067From000Witnesses[(indexAfter (n := 95) 67 (indexFromSlice (1 : Fin ((28 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row067From000[(indexAfter (n := 95) 67 (indexFromSlice (1 : Fin ((28 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row067From000Slice1Cell10 : Row067From000Claim (indexAfter (n := 95) 67 (indexFromSlice
    (1 : Fin ((28 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 67) (Row067From000Column (indexAfter
    (n := 95) 67 (indexFromSlice (1 : Fin ((28 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template219
      (Row067From000Witnesses[(indexAfter (n := 95) 67 (indexFromSlice (1 : Fin ((28 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row067From000[(indexAfter (n := 95) 67 (indexFromSlice (1 : Fin ((28 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row067From000Slice1Cell11 : Row067From000Claim (indexAfter (n := 95) 67 (indexFromSlice
    (1 : Fin ((28 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 67) (Row067From000Column (indexAfter
    (n := 95) 67 (indexFromSlice (1 : Fin ((28 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template219
      (Row067From000Witnesses[(indexAfter (n := 95) 67 (indexFromSlice (1 : Fin ((28 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row067From000[(indexAfter (n := 95) 67 (indexFromSlice (1 : Fin ((28 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row067From000Slice1 : ∀ j : Fin (indexSliceWidth 28 (1 : Fin ((28 + 15) / 16))),
    Row067From000Claim (indexAfter (n := 95) 67 (indexFromSlice (1 : Fin ((28 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row067From000Slice1Cell0
  · exact Row067From000Slice1Cell1
  · exact Row067From000Slice1Cell2
  · exact Row067From000Slice1Cell3
  · exact Row067From000Slice1Cell4
  · exact Row067From000Slice1Cell5
  · exact Row067From000Slice1Cell6
  · exact Row067From000Slice1Cell7
  · exact Row067From000Slice1Cell8
  · exact Row067From000Slice1Cell9
  · exact Row067From000Slice1Cell10
  · exact Row067From000Slice1Cell11

theorem Row067From000Tail : ∀ j : Fin 28, Row067From000Claim (indexAfter (n := 95) 67 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row067From000Slice0
  · exact Row067From000Slice1

theorem Row067From000Check : ∀ j : Fin 95, 67 ≤ j.val + 0 → Row067From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 67) Row067From000Tail j hupper


theorem Row067From000OK (j : Fin 95) (hupper : 67 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 67).val] = some F ∧
      decodeFlag root block.flags[(Row067From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row067From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row067From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block324.Rows064From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block324.Rows064From000

open EN.Certificate.ReplayGluingRows.Block324
    EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e



/-- The pattern keys and flag relabelings for row 068 starting at column 000. -/
noncomputable def Row068From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v04350 v06742;v04331 v0671\
    7;v04355 v06755;v04331 v06676;v04355 v06748;v07751 v10580;v07777 v10601;v07758 v10538;v07771 v\
    10615;v07719 v10433;v07764 v10587;v06742 v09273;v06676 v09231;v06748 v09292;v06761 v09285;v066\
    76 v09192;v06748 v09279;v10580 v11456;v10601 v11409;v10489 v11435;v10608 v11462;v10594 v11375;\
    v10433 v11289;v10587 v11328;v01373;v01310;v01389"

/-- The serialization and relabeling witnesses for row 068 from column 000. -/
noncomputable def Row068From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v04350/EN.Certificate.Repl\
    ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove305 v06742/EN.Certific\
    ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove601;v04331/EN.\
    Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove305 v0\
    6717/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMo\
    ve601;v04355/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
    2.maskMove305 v06755/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
    .Part0004.maskMove601;v04331/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
    askMoves.Part0002.maskMove307 v06676/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0004.maskMove602;v04355/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
    wsc2abe0806c6e.MaskMoves.Part0002.maskMove307 v06748/EN.Certificate.ReplayGluingRows.Block324.\
    SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove602;v07751/EN.Certificate.ReplayGluingRows.B\
    lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove310 v10580/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove603;v07777/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove310 v10601/EN.Certif\
    icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove603;v07758/E\
    N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove310 \
    v10538/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.mask\
    Move603;v07771/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
    002.maskMove310 v10615/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
    es.Part0004.maskMove603;v07719/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
    .MaskMoves.Part0002.maskMove310 v10433/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
    e0806c6e.MaskMoves.Part0004.maskMove603;v07764/EN.Certificate.ReplayGluingRows.Block324.Shared\
    Rowsc2abe0806c6e.MaskMoves.Part0002.maskMove310 v10587/EN.Certificate.ReplayGluingRows.Block32\
    4.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove603;v06742/EN.Certificate.ReplayGluingRows\
    .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove314 v09273/EN.Certificate.ReplayGl\
    uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove606;v06676/EN.Certificate.\
    ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove314 v09231/EN.Cert\
    ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove606;v06748\
    /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove31\
    4 v09292/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.ma\
    skMove606;v06761/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0002.maskMove314 v09285/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0004.maskMove606;v06676/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0002.maskMove315 v09192/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0004.maskMove606;v06748/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0002.maskMove315 v09279/EN.Certificate.ReplayGluingRows.Block\
    324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove606;v10580/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove318 v11456/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove610;v10601/EN.Certificat\
    e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove318 v11409/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove610;v104\
    89/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove\
    318 v11435/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.\
    maskMove610;v10608/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0002.maskMove318 v11462/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
    kMoves.Part0004.maskMove610;v10594/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
    6c6e.MaskMoves.Part0002.maskMove318 v11375/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
    c2abe0806c6e.MaskMoves.Part0004.maskMove610;v10433/EN.Certificate.ReplayGluingRows.Block324.Sh\
    aredRowsc2abe0806c6e.MaskMoves.Part0002.maskMove318 v11289/EN.Certificate.ReplayGluingRows.Blo\
    ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove610;v10587/EN.Certificate.ReplayGluing\
    Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove318 v11328/EN.Certificate.Repl\
    ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove610;v01373/EN.Certific\
    ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove32;v01310/EN.C\
    ertificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove32;v013\
    89/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove\
    32"

/-- The block column at an offset from column 000 in row 068. -/
noncomputable def Row068From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 068 from column 000. -/
abbrev Row068From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 68) (Row068From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row068From000Witnesses[j.val]?.getD []) (Row068From000[j.val]?.getD ([], [])).1 = true

theorem Row068From000Slice0Cell0 : Row068From000Claim (indexAfter (n := 95) 68 (indexFromSlice
    (0 : Fin ((27 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 68) (Row068From000Column (indexAfter
    (n := 95) 68 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template220
      (Row068From000Witnesses[(indexAfter (n := 95) 68 (indexFromSlice (0 : Fin ((27 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row068From000[(indexAfter (n := 95) 68 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row068From000Slice0Cell1 : Row068From000Claim (indexAfter (n := 95) 68 (indexFromSlice
    (0 : Fin ((27 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 68) (Row068From000Column (indexAfter
    (n := 95) 68 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template220
      (Row068From000Witnesses[(indexAfter (n := 95) 68 (indexFromSlice (0 : Fin ((27 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row068From000[(indexAfter (n := 95) 68 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row068From000Slice0Cell2 : Row068From000Claim (indexAfter (n := 95) 68 (indexFromSlice
    (0 : Fin ((27 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 68) (Row068From000Column (indexAfter
    (n := 95) 68 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template220
      (Row068From000Witnesses[(indexAfter (n := 95) 68 (indexFromSlice (0 : Fin ((27 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row068From000[(indexAfter (n := 95) 68 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row068From000Slice0Cell3 : Row068From000Claim (indexAfter (n := 95) 68 (indexFromSlice
    (0 : Fin ((27 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 68) (Row068From000Column (indexAfter
    (n := 95) 68 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template220
      (Row068From000Witnesses[(indexAfter (n := 95) 68 (indexFromSlice (0 : Fin ((27 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row068From000[(indexAfter (n := 95) 68 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row068From000Slice0Cell4 : Row068From000Claim (indexAfter (n := 95) 68 (indexFromSlice
    (0 : Fin ((27 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 68) (Row068From000Column (indexAfter
    (n := 95) 68 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template220
      (Row068From000Witnesses[(indexAfter (n := 95) 68 (indexFromSlice (0 : Fin ((27 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row068From000[(indexAfter (n := 95) 68 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row068From000Slice0Cell5 : Row068From000Claim (indexAfter (n := 95) 68 (indexFromSlice
    (0 : Fin ((27 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 68) (Row068From000Column (indexAfter
    (n := 95) 68 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template221
      (Row068From000Witnesses[(indexAfter (n := 95) 68 (indexFromSlice (0 : Fin ((27 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row068From000[(indexAfter (n := 95) 68 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row068From000Slice0Cell6 : Row068From000Claim (indexAfter (n := 95) 68 (indexFromSlice
    (0 : Fin ((27 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 68) (Row068From000Column (indexAfter
    (n := 95) 68 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template221
      (Row068From000Witnesses[(indexAfter (n := 95) 68 (indexFromSlice (0 : Fin ((27 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row068From000[(indexAfter (n := 95) 68 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row068From000Slice0Cell7 : Row068From000Claim (indexAfter (n := 95) 68 (indexFromSlice
    (0 : Fin ((27 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 68) (Row068From000Column (indexAfter
    (n := 95) 68 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template221
      (Row068From000Witnesses[(indexAfter (n := 95) 68 (indexFromSlice (0 : Fin ((27 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row068From000[(indexAfter (n := 95) 68 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row068From000Slice0Cell8 : Row068From000Claim (indexAfter (n := 95) 68 (indexFromSlice
    (0 : Fin ((27 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 68) (Row068From000Column (indexAfter
    (n := 95) 68 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template221
      (Row068From000Witnesses[(indexAfter (n := 95) 68 (indexFromSlice (0 : Fin ((27 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row068From000[(indexAfter (n := 95) 68 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row068From000Slice0Cell9 : Row068From000Claim (indexAfter (n := 95) 68 (indexFromSlice
    (0 : Fin ((27 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 68) (Row068From000Column (indexAfter
    (n := 95) 68 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template221
      (Row068From000Witnesses[(indexAfter (n := 95) 68 (indexFromSlice (0 : Fin ((27 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row068From000[(indexAfter (n := 95) 68 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row068From000Slice0Cell10 : Row068From000Claim (indexAfter (n := 95) 68 (indexFromSlice
    (0 : Fin ((27 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 68) (Row068From000Column (indexAfter
    (n := 95) 68 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template221
      (Row068From000Witnesses[(indexAfter (n := 95) 68 (indexFromSlice (0 : Fin ((27 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row068From000[(indexAfter (n := 95) 68 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row068From000Slice0Cell11 : Row068From000Claim (indexAfter (n := 95) 68 (indexFromSlice
    (0 : Fin ((27 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 68) (Row068From000Column (indexAfter
    (n := 95) 68 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template222
      (Row068From000Witnesses[(indexAfter (n := 95) 68 (indexFromSlice (0 : Fin ((27 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row068From000[(indexAfter (n := 95) 68 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row068From000Slice0Cell12 : Row068From000Claim (indexAfter (n := 95) 68 (indexFromSlice
    (0 : Fin ((27 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 68) (Row068From000Column (indexAfter
    (n := 95) 68 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template222
      (Row068From000Witnesses[(indexAfter (n := 95) 68 (indexFromSlice (0 : Fin ((27 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row068From000[(indexAfter (n := 95) 68 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row068From000Slice0Cell13 : Row068From000Claim (indexAfter (n := 95) 68 (indexFromSlice
    (0 : Fin ((27 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 68) (Row068From000Column (indexAfter
    (n := 95) 68 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template222
      (Row068From000Witnesses[(indexAfter (n := 95) 68 (indexFromSlice (0 : Fin ((27 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row068From000[(indexAfter (n := 95) 68 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row068From000Slice0Cell14 : Row068From000Claim (indexAfter (n := 95) 68 (indexFromSlice
    (0 : Fin ((27 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 68) (Row068From000Column (indexAfter
    (n := 95) 68 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template222
      (Row068From000Witnesses[(indexAfter (n := 95) 68 (indexFromSlice (0 : Fin ((27 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row068From000[(indexAfter (n := 95) 68 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row068From000Slice0Cell15 : Row068From000Claim (indexAfter (n := 95) 68 (indexFromSlice
    (0 : Fin ((27 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 68) (Row068From000Column (indexAfter
    (n := 95) 68 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template222
      (Row068From000Witnesses[(indexAfter (n := 95) 68 (indexFromSlice (0 : Fin ((27 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row068From000[(indexAfter (n := 95) 68 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row068From000Slice0 : ∀ j : Fin (indexSliceWidth 27 (0 : Fin ((27 + 15) / 16))),
    Row068From000Claim (indexAfter (n := 95) 68 (indexFromSlice (0 : Fin ((27 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row068From000Slice0Cell0
  · exact Row068From000Slice0Cell1
  · exact Row068From000Slice0Cell2
  · exact Row068From000Slice0Cell3
  · exact Row068From000Slice0Cell4
  · exact Row068From000Slice0Cell5
  · exact Row068From000Slice0Cell6
  · exact Row068From000Slice0Cell7
  · exact Row068From000Slice0Cell8
  · exact Row068From000Slice0Cell9
  · exact Row068From000Slice0Cell10
  · exact Row068From000Slice0Cell11
  · exact Row068From000Slice0Cell12
  · exact Row068From000Slice0Cell13
  · exact Row068From000Slice0Cell14
  · exact Row068From000Slice0Cell15

theorem Row068From000Slice1Cell0 : Row068From000Claim (indexAfter (n := 95) 68 (indexFromSlice
    (1 : Fin ((27 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 68) (Row068From000Column (indexAfter
    (n := 95) 68 (indexFromSlice (1 : Fin ((27 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template222
      (Row068From000Witnesses[(indexAfter (n := 95) 68 (indexFromSlice (1 : Fin ((27 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row068From000[(indexAfter (n := 95) 68 (indexFromSlice (1 : Fin ((27 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row068From000Slice1Cell1 : Row068From000Claim (indexAfter (n := 95) 68 (indexFromSlice
    (1 : Fin ((27 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 68) (Row068From000Column (indexAfter
    (n := 95) 68 (indexFromSlice (1 : Fin ((27 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template223
      (Row068From000Witnesses[(indexAfter (n := 95) 68 (indexFromSlice (1 : Fin ((27 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row068From000[(indexAfter (n := 95) 68 (indexFromSlice (1 : Fin ((27 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row068From000Slice1Cell2 : Row068From000Claim (indexAfter (n := 95) 68 (indexFromSlice
    (1 : Fin ((27 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 68) (Row068From000Column (indexAfter
    (n := 95) 68 (indexFromSlice (1 : Fin ((27 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template223
      (Row068From000Witnesses[(indexAfter (n := 95) 68 (indexFromSlice (1 : Fin ((27 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row068From000[(indexAfter (n := 95) 68 (indexFromSlice (1 : Fin ((27 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row068From000Slice1Cell3 : Row068From000Claim (indexAfter (n := 95) 68 (indexFromSlice
    (1 : Fin ((27 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 68) (Row068From000Column (indexAfter
    (n := 95) 68 (indexFromSlice (1 : Fin ((27 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template223
      (Row068From000Witnesses[(indexAfter (n := 95) 68 (indexFromSlice (1 : Fin ((27 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row068From000[(indexAfter (n := 95) 68 (indexFromSlice (1 : Fin ((27 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row068From000Slice1Cell4 : Row068From000Claim (indexAfter (n := 95) 68 (indexFromSlice
    (1 : Fin ((27 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 68) (Row068From000Column (indexAfter
    (n := 95) 68 (indexFromSlice (1 : Fin ((27 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template223
      (Row068From000Witnesses[(indexAfter (n := 95) 68 (indexFromSlice (1 : Fin ((27 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row068From000[(indexAfter (n := 95) 68 (indexFromSlice (1 : Fin ((27 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row068From000Slice1Cell5 : Row068From000Claim (indexAfter (n := 95) 68 (indexFromSlice
    (1 : Fin ((27 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 68) (Row068From000Column (indexAfter
    (n := 95) 68 (indexFromSlice (1 : Fin ((27 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template223
      (Row068From000Witnesses[(indexAfter (n := 95) 68 (indexFromSlice (1 : Fin ((27 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row068From000[(indexAfter (n := 95) 68 (indexFromSlice (1 : Fin ((27 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row068From000Slice1Cell6 : Row068From000Claim (indexAfter (n := 95) 68 (indexFromSlice
    (1 : Fin ((27 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 68) (Row068From000Column (indexAfter
    (n := 95) 68 (indexFromSlice (1 : Fin ((27 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template223
      (Row068From000Witnesses[(indexAfter (n := 95) 68 (indexFromSlice (1 : Fin ((27 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row068From000[(indexAfter (n := 95) 68 (indexFromSlice (1 : Fin ((27 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row068From000Slice1Cell7 : Row068From000Claim (indexAfter (n := 95) 68 (indexFromSlice
    (1 : Fin ((27 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 68) (Row068From000Column (indexAfter
    (n := 95) 68 (indexFromSlice (1 : Fin ((27 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template223
      (Row068From000Witnesses[(indexAfter (n := 95) 68 (indexFromSlice (1 : Fin ((27 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row068From000[(indexAfter (n := 95) 68 (indexFromSlice (1 : Fin ((27 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row068From000Slice1Cell8 : Row068From000Claim (indexAfter (n := 95) 68 (indexFromSlice
    (1 : Fin ((27 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 68) (Row068From000Column (indexAfter
    (n := 95) 68 (indexFromSlice (1 : Fin ((27 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template224
      (Row068From000Witnesses[(indexAfter (n := 95) 68 (indexFromSlice (1 : Fin ((27 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row068From000[(indexAfter (n := 95) 68 (indexFromSlice (1 : Fin ((27 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row068From000Slice1Cell9 : Row068From000Claim (indexAfter (n := 95) 68 (indexFromSlice
    (1 : Fin ((27 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 68) (Row068From000Column (indexAfter
    (n := 95) 68 (indexFromSlice (1 : Fin ((27 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template224
      (Row068From000Witnesses[(indexAfter (n := 95) 68 (indexFromSlice (1 : Fin ((27 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row068From000[(indexAfter (n := 95) 68 (indexFromSlice (1 : Fin ((27 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row068From000Slice1Cell10 : Row068From000Claim (indexAfter (n := 95) 68 (indexFromSlice
    (1 : Fin ((27 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 68) (Row068From000Column (indexAfter
    (n := 95) 68 (indexFromSlice (1 : Fin ((27 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template224
      (Row068From000Witnesses[(indexAfter (n := 95) 68 (indexFromSlice (1 : Fin ((27 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row068From000[(indexAfter (n := 95) 68 (indexFromSlice (1 : Fin ((27 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row068From000Slice1 : ∀ j : Fin (indexSliceWidth 27 (1 : Fin ((27 + 15) / 16))),
    Row068From000Claim (indexAfter (n := 95) 68 (indexFromSlice (1 : Fin ((27 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row068From000Slice1Cell0
  · exact Row068From000Slice1Cell1
  · exact Row068From000Slice1Cell2
  · exact Row068From000Slice1Cell3
  · exact Row068From000Slice1Cell4
  · exact Row068From000Slice1Cell5
  · exact Row068From000Slice1Cell6
  · exact Row068From000Slice1Cell7
  · exact Row068From000Slice1Cell8
  · exact Row068From000Slice1Cell9
  · exact Row068From000Slice1Cell10

theorem Row068From000Tail : ∀ j : Fin 27, Row068From000Claim (indexAfter (n := 95) 68 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row068From000Slice0
  · exact Row068From000Slice1

theorem Row068From000Check : ∀ j : Fin 95, 68 ≤ j.val + 0 → Row068From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 68) Row068From000Tail j hupper


theorem Row068From000OK (j : Fin 95) (hupper : 68 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 68).val] = some F ∧
      decodeFlag root block.flags[(Row068From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row068From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row068From000Check j hupper)



/-- The pattern keys and flag relabelings for row 069 starting at column 000. -/
noncomputable def Row069From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v04319 v06711;v0433\
      7 v06730;v04325 v06669;v04343 v06723;v07758 v10538;v07818 v10559;v07784 v10531;v07804 v1\
      0573;v07726 v10426;v07797 v10545;v06676 v09231;v06656 v09218;v06683 v09259;v06704 v09245\
      \x3bv06663 v09185;v06690 v09238;v10489 v11435;v10510 v11402;v10475 v11422;v10517 v11442;\
      v10503 v11361;v10419 v11282;v10496 v11321;v01310;v01273;v01331"

/-- The serialization and relabeling witnesses for row 069 from column 000. -/
noncomputable def Row069From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v04319/EN.Certificate.Rep\
    layGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove305 v06711/EN.Certifi\
    cate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove601;v04337/EN\
    .Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove305 v\
    06730/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskM\
    ove601;v04325/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part00\
    02.maskMove306 v06669/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMove\
    s.Part0004.maskMove602;v04343/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.\
    MaskMoves.Part0002.maskMove306 v06723/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe\
    0806c6e.MaskMoves.Part0004.maskMove602;v07758/EN.Certificate.ReplayGluingRows.Block324.SharedR\
    owsc2abe0806c6e.MaskMoves.Part0002.maskMove310 v10538/EN.Certificate.ReplayGluingRows.Block324\
    .SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove603;v07818/EN.Certificate.ReplayGluingRows.\
    Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove310 v10559/EN.Certificate.ReplayGlu\
    ingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove603;v07784/EN.Certificate.R\
    eplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove310 v10531/EN.Certi\
    ficate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove603;v07804/\
    EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove31\
    0 v10573/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.ma\
    skMove603;v07726/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0002.maskMove310 v10426/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0004.maskMove603;v07797/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0002.maskMove310 v10545/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0004.maskMove603;v06676/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0002.maskMove314 v09231/EN.Certificate.ReplayGluingRows.Block\
    324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove606;v06656/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove314 v09218/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove606;v06683/EN.Certificat\
    e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove314 v09259/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove606;v067\
    04/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove\
    314 v09245/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.\
    maskMove606;v06663/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0002.maskMove314 v09185/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
    kMoves.Part0004.maskMove606;v06690/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
    6c6e.MaskMoves.Part0002.maskMove314 v09238/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
    c2abe0806c6e.MaskMoves.Part0004.maskMove606;v10489/EN.Certificate.ReplayGluingRows.Block324.Sh\
    aredRowsc2abe0806c6e.MaskMoves.Part0002.maskMove318 v11435/EN.Certificate.ReplayGluingRows.Blo\
    ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove610;v10510/EN.Certificate.ReplayGluing\
    Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove318 v11402/EN.Certificate.Repl\
    ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove610;v10475/EN.Certific\
    ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove318 v11422/EN.\
    Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove610;v1\
    0517/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMo\
    ve318 v11442/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
    4.maskMove610;v10503/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
    .Part0002.maskMove318 v11361/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
    askMoves.Part0004.maskMove610;v10419/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0002.maskMove318 v11282/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
    wsc2abe0806c6e.MaskMoves.Part0004.maskMove610;v10496/EN.Certificate.ReplayGluingRows.Block324.\
    SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove318 v11321/EN.Certificate.ReplayGluingRows.B\
    lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove610;v01310/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove32;v01273/EN.Certificate.Rep\
    layGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove32;v01331/EN.Certific\
    ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove32"

/-- The block column at an offset from column 000 in row 069. -/
noncomputable def Row069From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 069 from column 000. -/
abbrev Row069From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 69) (Row069From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row069From000Witnesses[j.val]?.getD []) (Row069From000[j.val]?.getD ([], [])).1 = true

theorem Row069From000Slice0Cell0 : Row069From000Claim (indexAfter (n := 95) 69 (indexFromSlice
    (0 : Fin ((26 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 69) (Row069From000Column (indexAfter
    (n := 95) 69 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template220
      (Row069From000Witnesses[(indexAfter (n := 95) 69 (indexFromSlice (0 : Fin ((26 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row069From000[(indexAfter (n := 95) 69 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row069From000Slice0Cell1 : Row069From000Claim (indexAfter (n := 95) 69 (indexFromSlice
    (0 : Fin ((26 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 69) (Row069From000Column (indexAfter
    (n := 95) 69 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template220
      (Row069From000Witnesses[(indexAfter (n := 95) 69 (indexFromSlice (0 : Fin ((26 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row069From000[(indexAfter (n := 95) 69 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row069From000Slice0Cell2 : Row069From000Claim (indexAfter (n := 95) 69 (indexFromSlice
    (0 : Fin ((26 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 69) (Row069From000Column (indexAfter
    (n := 95) 69 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template220
      (Row069From000Witnesses[(indexAfter (n := 95) 69 (indexFromSlice (0 : Fin ((26 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row069From000[(indexAfter (n := 95) 69 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row069From000Slice0Cell3 : Row069From000Claim (indexAfter (n := 95) 69 (indexFromSlice
    (0 : Fin ((26 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 69) (Row069From000Column (indexAfter
    (n := 95) 69 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template220
      (Row069From000Witnesses[(indexAfter (n := 95) 69 (indexFromSlice (0 : Fin ((26 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row069From000[(indexAfter (n := 95) 69 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row069From000Slice0Cell4 : Row069From000Claim (indexAfter (n := 95) 69 (indexFromSlice
    (0 : Fin ((26 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 69) (Row069From000Column (indexAfter
    (n := 95) 69 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template221
      (Row069From000Witnesses[(indexAfter (n := 95) 69 (indexFromSlice (0 : Fin ((26 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row069From000[(indexAfter (n := 95) 69 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row069From000Slice0Cell5 : Row069From000Claim (indexAfter (n := 95) 69 (indexFromSlice
    (0 : Fin ((26 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 69) (Row069From000Column (indexAfter
    (n := 95) 69 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template221
      (Row069From000Witnesses[(indexAfter (n := 95) 69 (indexFromSlice (0 : Fin ((26 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row069From000[(indexAfter (n := 95) 69 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row069From000Slice0Cell6 : Row069From000Claim (indexAfter (n := 95) 69 (indexFromSlice
    (0 : Fin ((26 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 69) (Row069From000Column (indexAfter
    (n := 95) 69 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template221
      (Row069From000Witnesses[(indexAfter (n := 95) 69 (indexFromSlice (0 : Fin ((26 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row069From000[(indexAfter (n := 95) 69 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row069From000Slice0Cell7 : Row069From000Claim (indexAfter (n := 95) 69 (indexFromSlice
    (0 : Fin ((26 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 69) (Row069From000Column (indexAfter
    (n := 95) 69 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template221
      (Row069From000Witnesses[(indexAfter (n := 95) 69 (indexFromSlice (0 : Fin ((26 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row069From000[(indexAfter (n := 95) 69 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row069From000Slice0Cell8 : Row069From000Claim (indexAfter (n := 95) 69 (indexFromSlice
    (0 : Fin ((26 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 69) (Row069From000Column (indexAfter
    (n := 95) 69 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template221
      (Row069From000Witnesses[(indexAfter (n := 95) 69 (indexFromSlice (0 : Fin ((26 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row069From000[(indexAfter (n := 95) 69 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row069From000Slice0Cell9 : Row069From000Claim (indexAfter (n := 95) 69 (indexFromSlice
    (0 : Fin ((26 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 69) (Row069From000Column (indexAfter
    (n := 95) 69 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template221
      (Row069From000Witnesses[(indexAfter (n := 95) 69 (indexFromSlice (0 : Fin ((26 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row069From000[(indexAfter (n := 95) 69 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row069From000Slice0Cell10 : Row069From000Claim (indexAfter (n := 95) 69 (indexFromSlice
    (0 : Fin ((26 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 69) (Row069From000Column (indexAfter
    (n := 95) 69 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template222
      (Row069From000Witnesses[(indexAfter (n := 95) 69 (indexFromSlice (0 : Fin ((26 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row069From000[(indexAfter (n := 95) 69 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row069From000Slice0Cell11 : Row069From000Claim (indexAfter (n := 95) 69 (indexFromSlice
    (0 : Fin ((26 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 69) (Row069From000Column (indexAfter
    (n := 95) 69 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template222
      (Row069From000Witnesses[(indexAfter (n := 95) 69 (indexFromSlice (0 : Fin ((26 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row069From000[(indexAfter (n := 95) 69 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row069From000Slice0Cell12 : Row069From000Claim (indexAfter (n := 95) 69 (indexFromSlice
    (0 : Fin ((26 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 69) (Row069From000Column (indexAfter
    (n := 95) 69 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template222
      (Row069From000Witnesses[(indexAfter (n := 95) 69 (indexFromSlice (0 : Fin ((26 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row069From000[(indexAfter (n := 95) 69 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row069From000Slice0Cell13 : Row069From000Claim (indexAfter (n := 95) 69 (indexFromSlice
    (0 : Fin ((26 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 69) (Row069From000Column (indexAfter
    (n := 95) 69 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template222
      (Row069From000Witnesses[(indexAfter (n := 95) 69 (indexFromSlice (0 : Fin ((26 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row069From000[(indexAfter (n := 95) 69 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row069From000Slice0Cell14 : Row069From000Claim (indexAfter (n := 95) 69 (indexFromSlice
    (0 : Fin ((26 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 69) (Row069From000Column (indexAfter
    (n := 95) 69 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template222
      (Row069From000Witnesses[(indexAfter (n := 95) 69 (indexFromSlice (0 : Fin ((26 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row069From000[(indexAfter (n := 95) 69 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row069From000Slice0Cell15 : Row069From000Claim (indexAfter (n := 95) 69 (indexFromSlice
    (0 : Fin ((26 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 69) (Row069From000Column (indexAfter
    (n := 95) 69 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template222
      (Row069From000Witnesses[(indexAfter (n := 95) 69 (indexFromSlice (0 : Fin ((26 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row069From000[(indexAfter (n := 95) 69 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row069From000Slice0 : ∀ j : Fin (indexSliceWidth 26 (0 : Fin ((26 + 15) / 16))),
    Row069From000Claim (indexAfter (n := 95) 69 (indexFromSlice (0 : Fin ((26 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row069From000Slice0Cell0
  · exact Row069From000Slice0Cell1
  · exact Row069From000Slice0Cell2
  · exact Row069From000Slice0Cell3
  · exact Row069From000Slice0Cell4
  · exact Row069From000Slice0Cell5
  · exact Row069From000Slice0Cell6
  · exact Row069From000Slice0Cell7
  · exact Row069From000Slice0Cell8
  · exact Row069From000Slice0Cell9
  · exact Row069From000Slice0Cell10
  · exact Row069From000Slice0Cell11
  · exact Row069From000Slice0Cell12
  · exact Row069From000Slice0Cell13
  · exact Row069From000Slice0Cell14
  · exact Row069From000Slice0Cell15

theorem Row069From000Slice1Cell0 : Row069From000Claim (indexAfter (n := 95) 69 (indexFromSlice
    (1 : Fin ((26 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 69) (Row069From000Column (indexAfter
    (n := 95) 69 (indexFromSlice (1 : Fin ((26 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template223
      (Row069From000Witnesses[(indexAfter (n := 95) 69 (indexFromSlice (1 : Fin ((26 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row069From000[(indexAfter (n := 95) 69 (indexFromSlice (1 : Fin ((26 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row069From000Slice1Cell1 : Row069From000Claim (indexAfter (n := 95) 69 (indexFromSlice
    (1 : Fin ((26 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 69) (Row069From000Column (indexAfter
    (n := 95) 69 (indexFromSlice (1 : Fin ((26 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template223
      (Row069From000Witnesses[(indexAfter (n := 95) 69 (indexFromSlice (1 : Fin ((26 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row069From000[(indexAfter (n := 95) 69 (indexFromSlice (1 : Fin ((26 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row069From000Slice1Cell2 : Row069From000Claim (indexAfter (n := 95) 69 (indexFromSlice
    (1 : Fin ((26 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 69) (Row069From000Column (indexAfter
    (n := 95) 69 (indexFromSlice (1 : Fin ((26 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template223
      (Row069From000Witnesses[(indexAfter (n := 95) 69 (indexFromSlice (1 : Fin ((26 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row069From000[(indexAfter (n := 95) 69 (indexFromSlice (1 : Fin ((26 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row069From000Slice1Cell3 : Row069From000Claim (indexAfter (n := 95) 69 (indexFromSlice
    (1 : Fin ((26 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 69) (Row069From000Column (indexAfter
    (n := 95) 69 (indexFromSlice (1 : Fin ((26 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template223
      (Row069From000Witnesses[(indexAfter (n := 95) 69 (indexFromSlice (1 : Fin ((26 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row069From000[(indexAfter (n := 95) 69 (indexFromSlice (1 : Fin ((26 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row069From000Slice1Cell4 : Row069From000Claim (indexAfter (n := 95) 69 (indexFromSlice
    (1 : Fin ((26 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 69) (Row069From000Column (indexAfter
    (n := 95) 69 (indexFromSlice (1 : Fin ((26 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template223
      (Row069From000Witnesses[(indexAfter (n := 95) 69 (indexFromSlice (1 : Fin ((26 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row069From000[(indexAfter (n := 95) 69 (indexFromSlice (1 : Fin ((26 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row069From000Slice1Cell5 : Row069From000Claim (indexAfter (n := 95) 69 (indexFromSlice
    (1 : Fin ((26 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 69) (Row069From000Column (indexAfter
    (n := 95) 69 (indexFromSlice (1 : Fin ((26 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template223
      (Row069From000Witnesses[(indexAfter (n := 95) 69 (indexFromSlice (1 : Fin ((26 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row069From000[(indexAfter (n := 95) 69 (indexFromSlice (1 : Fin ((26 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row069From000Slice1Cell6 : Row069From000Claim (indexAfter (n := 95) 69 (indexFromSlice
    (1 : Fin ((26 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 69) (Row069From000Column (indexAfter
    (n := 95) 69 (indexFromSlice (1 : Fin ((26 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template223
      (Row069From000Witnesses[(indexAfter (n := 95) 69 (indexFromSlice (1 : Fin ((26 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row069From000[(indexAfter (n := 95) 69 (indexFromSlice (1 : Fin ((26 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row069From000Slice1Cell7 : Row069From000Claim (indexAfter (n := 95) 69 (indexFromSlice
    (1 : Fin ((26 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 69) (Row069From000Column (indexAfter
    (n := 95) 69 (indexFromSlice (1 : Fin ((26 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template224
      (Row069From000Witnesses[(indexAfter (n := 95) 69 (indexFromSlice (1 : Fin ((26 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row069From000[(indexAfter (n := 95) 69 (indexFromSlice (1 : Fin ((26 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row069From000Slice1Cell8 : Row069From000Claim (indexAfter (n := 95) 69 (indexFromSlice
    (1 : Fin ((26 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 69) (Row069From000Column (indexAfter
    (n := 95) 69 (indexFromSlice (1 : Fin ((26 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template224
      (Row069From000Witnesses[(indexAfter (n := 95) 69 (indexFromSlice (1 : Fin ((26 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row069From000[(indexAfter (n := 95) 69 (indexFromSlice (1 : Fin ((26 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row069From000Slice1Cell9 : Row069From000Claim (indexAfter (n := 95) 69 (indexFromSlice
    (1 : Fin ((26 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 69) (Row069From000Column (indexAfter
    (n := 95) 69 (indexFromSlice (1 : Fin ((26 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template224
      (Row069From000Witnesses[(indexAfter (n := 95) 69 (indexFromSlice (1 : Fin ((26 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row069From000[(indexAfter (n := 95) 69 (indexFromSlice (1 : Fin ((26 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row069From000Slice1 : ∀ j : Fin (indexSliceWidth 26 (1 : Fin ((26 + 15) / 16))),
    Row069From000Claim (indexAfter (n := 95) 69 (indexFromSlice (1 : Fin ((26 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row069From000Slice1Cell0
  · exact Row069From000Slice1Cell1
  · exact Row069From000Slice1Cell2
  · exact Row069From000Slice1Cell3
  · exact Row069From000Slice1Cell4
  · exact Row069From000Slice1Cell5
  · exact Row069From000Slice1Cell6
  · exact Row069From000Slice1Cell7
  · exact Row069From000Slice1Cell8
  · exact Row069From000Slice1Cell9

theorem Row069From000Tail : ∀ j : Fin 26, Row069From000Claim (indexAfter (n := 95) 69 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row069From000Slice0
  · exact Row069From000Slice1

theorem Row069From000Check : ∀ j : Fin 95, 69 ≤ j.val + 0 → Row069From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 69) Row069From000Tail j hupper


theorem Row069From000OK (j : Fin 95) (hupper : 69 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 69).val] = some F ∧
      decodeFlag root block.flags[(Row069From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row069From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row069From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block324.Rows064From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block324.Rows064From000

open EN.Certificate.ReplayGluingRows.Block324
    EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e



/-- The pattern keys and flag relabelings for row 070 starting at column 000. -/
noncomputable def Row070From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v04361 v06794;v04343 v06\
    697;v04367 v06780;v07771 v10615;v07857 v10699;v07804 v10573;v07844 v10720;v07739 v10468;v0783\
    1 v10650;v06748 v09292;v06683 v09259;v06767 v09346;v06787 v09332;v06690 v09211;v06774 v09312;v\
    10608 v11462;v10692 v11415;v10517 v11442;v10706 v11469;v10671 v11382;v10461 v11295;v10643 v113\
    34;v01389;v01331;v01410"

/-- The serialization and relabeling witnesses for row 070 from column 000. -/
noncomputable def Row070From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v04361/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove305 v06794/EN.Certif\
    icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove601;v04343/E\
    N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove307 \
    v06697/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.mask\
    Move602;v04367/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
    002.maskMove306 v06780/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
    es.Part0004.maskMove602;v07771/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
    .MaskMoves.Part0002.maskMove310 v10615/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
    e0806c6e.MaskMoves.Part0004.maskMove603;v07857/EN.Certificate.ReplayGluingRows.Block324.Shared\
    Rowsc2abe0806c6e.MaskMoves.Part0002.maskMove310 v10699/EN.Certificate.ReplayGluingRows.Block32\
    4.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove603;v07804/EN.Certificate.ReplayGluingRows\
    .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove310 v10573/EN.Certificate.ReplayGl\
    uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove603;v07844/EN.Certificate.\
    ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove310 v10720/EN.Cert\
    ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove603;v07739\
    /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove31\
    0 v10468/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.ma\
    skMove603;v07831/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0002.maskMove310 v10650/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0004.maskMove603;v06748/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0002.maskMove314 v09292/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0004.maskMove606;v06683/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0002.maskMove314 v09259/EN.Certificate.ReplayGluingRows.Block\
    324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove606;v06767/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove314 v09346/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove606;v06787/EN.Certificat\
    e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove314 v09332/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove606;v066\
    90/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove\
    315 v09211/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.\
    maskMove606;v06774/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0002.maskMove314 v09312/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
    kMoves.Part0004.maskMove606;v10608/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
    6c6e.MaskMoves.Part0002.maskMove318 v11462/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
    c2abe0806c6e.MaskMoves.Part0004.maskMove610;v10692/EN.Certificate.ReplayGluingRows.Block324.Sh\
    aredRowsc2abe0806c6e.MaskMoves.Part0002.maskMove318 v11415/EN.Certificate.ReplayGluingRows.Blo\
    ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove610;v10517/EN.Certificate.ReplayGluing\
    Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove318 v11442/EN.Certificate.Repl\
    ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove610;v10706/EN.Certific\
    ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove318 v11469/EN.\
    Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove610;v1\
    0671/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMo\
    ve318 v11382/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
    4.maskMove610;v10461/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
    .Part0002.maskMove318 v11295/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
    askMoves.Part0004.maskMove610;v10643/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0002.maskMove318 v11334/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
    wsc2abe0806c6e.MaskMoves.Part0004.maskMove610;v01389/EN.Certificate.ReplayGluingRows.Block324.\
    SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove32;v01331/EN.Certificate.ReplayGluingRows.Bl\
    ock324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove32;v01410/EN.Certificate.ReplayGluing\
    Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove32"

/-- The block column at an offset from column 000 in row 070. -/
noncomputable def Row070From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 070 from column 000. -/
abbrev Row070From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 70) (Row070From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row070From000Witnesses[j.val]?.getD []) (Row070From000[j.val]?.getD ([], [])).1 = true

theorem Row070From000Slice0Cell0 : Row070From000Claim (indexAfter (n := 95) 70 (indexFromSlice
    (0 : Fin ((25 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 70) (Row070From000Column (indexAfter
    (n := 95) 70 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template220
      (Row070From000Witnesses[(indexAfter (n := 95) 70 (indexFromSlice (0 : Fin ((25 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row070From000[(indexAfter (n := 95) 70 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row070From000Slice0Cell1 : Row070From000Claim (indexAfter (n := 95) 70 (indexFromSlice
    (0 : Fin ((25 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 70) (Row070From000Column (indexAfter
    (n := 95) 70 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template220
      (Row070From000Witnesses[(indexAfter (n := 95) 70 (indexFromSlice (0 : Fin ((25 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row070From000[(indexAfter (n := 95) 70 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row070From000Slice0Cell2 : Row070From000Claim (indexAfter (n := 95) 70 (indexFromSlice
    (0 : Fin ((25 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 70) (Row070From000Column (indexAfter
    (n := 95) 70 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template220
      (Row070From000Witnesses[(indexAfter (n := 95) 70 (indexFromSlice (0 : Fin ((25 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row070From000[(indexAfter (n := 95) 70 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row070From000Slice0Cell3 : Row070From000Claim (indexAfter (n := 95) 70 (indexFromSlice
    (0 : Fin ((25 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 70) (Row070From000Column (indexAfter
    (n := 95) 70 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template221
      (Row070From000Witnesses[(indexAfter (n := 95) 70 (indexFromSlice (0 : Fin ((25 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row070From000[(indexAfter (n := 95) 70 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row070From000Slice0Cell4 : Row070From000Claim (indexAfter (n := 95) 70 (indexFromSlice
    (0 : Fin ((25 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 70) (Row070From000Column (indexAfter
    (n := 95) 70 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template221
      (Row070From000Witnesses[(indexAfter (n := 95) 70 (indexFromSlice (0 : Fin ((25 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row070From000[(indexAfter (n := 95) 70 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row070From000Slice0Cell5 : Row070From000Claim (indexAfter (n := 95) 70 (indexFromSlice
    (0 : Fin ((25 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 70) (Row070From000Column (indexAfter
    (n := 95) 70 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template221
      (Row070From000Witnesses[(indexAfter (n := 95) 70 (indexFromSlice (0 : Fin ((25 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row070From000[(indexAfter (n := 95) 70 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row070From000Slice0Cell6 : Row070From000Claim (indexAfter (n := 95) 70 (indexFromSlice
    (0 : Fin ((25 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 70) (Row070From000Column (indexAfter
    (n := 95) 70 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template221
      (Row070From000Witnesses[(indexAfter (n := 95) 70 (indexFromSlice (0 : Fin ((25 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row070From000[(indexAfter (n := 95) 70 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row070From000Slice0Cell7 : Row070From000Claim (indexAfter (n := 95) 70 (indexFromSlice
    (0 : Fin ((25 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 70) (Row070From000Column (indexAfter
    (n := 95) 70 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template221
      (Row070From000Witnesses[(indexAfter (n := 95) 70 (indexFromSlice (0 : Fin ((25 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row070From000[(indexAfter (n := 95) 70 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row070From000Slice0Cell8 : Row070From000Claim (indexAfter (n := 95) 70 (indexFromSlice
    (0 : Fin ((25 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 70) (Row070From000Column (indexAfter
    (n := 95) 70 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template221
      (Row070From000Witnesses[(indexAfter (n := 95) 70 (indexFromSlice (0 : Fin ((25 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row070From000[(indexAfter (n := 95) 70 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row070From000Slice0Cell9 : Row070From000Claim (indexAfter (n := 95) 70 (indexFromSlice
    (0 : Fin ((25 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 70) (Row070From000Column (indexAfter
    (n := 95) 70 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template222
      (Row070From000Witnesses[(indexAfter (n := 95) 70 (indexFromSlice (0 : Fin ((25 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row070From000[(indexAfter (n := 95) 70 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row070From000Slice0Cell10 : Row070From000Claim (indexAfter (n := 95) 70 (indexFromSlice
    (0 : Fin ((25 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 70) (Row070From000Column (indexAfter
    (n := 95) 70 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template222
      (Row070From000Witnesses[(indexAfter (n := 95) 70 (indexFromSlice (0 : Fin ((25 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row070From000[(indexAfter (n := 95) 70 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row070From000Slice0Cell11 : Row070From000Claim (indexAfter (n := 95) 70 (indexFromSlice
    (0 : Fin ((25 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 70) (Row070From000Column (indexAfter
    (n := 95) 70 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template222
      (Row070From000Witnesses[(indexAfter (n := 95) 70 (indexFromSlice (0 : Fin ((25 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row070From000[(indexAfter (n := 95) 70 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row070From000Slice0Cell12 : Row070From000Claim (indexAfter (n := 95) 70 (indexFromSlice
    (0 : Fin ((25 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 70) (Row070From000Column (indexAfter
    (n := 95) 70 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template222
      (Row070From000Witnesses[(indexAfter (n := 95) 70 (indexFromSlice (0 : Fin ((25 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row070From000[(indexAfter (n := 95) 70 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row070From000Slice0Cell13 : Row070From000Claim (indexAfter (n := 95) 70 (indexFromSlice
    (0 : Fin ((25 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 70) (Row070From000Column (indexAfter
    (n := 95) 70 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template222
      (Row070From000Witnesses[(indexAfter (n := 95) 70 (indexFromSlice (0 : Fin ((25 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row070From000[(indexAfter (n := 95) 70 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row070From000Slice0Cell14 : Row070From000Claim (indexAfter (n := 95) 70 (indexFromSlice
    (0 : Fin ((25 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 70) (Row070From000Column (indexAfter
    (n := 95) 70 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template222
      (Row070From000Witnesses[(indexAfter (n := 95) 70 (indexFromSlice (0 : Fin ((25 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row070From000[(indexAfter (n := 95) 70 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row070From000Slice0Cell15 : Row070From000Claim (indexAfter (n := 95) 70 (indexFromSlice
    (0 : Fin ((25 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 70) (Row070From000Column (indexAfter
    (n := 95) 70 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template223
      (Row070From000Witnesses[(indexAfter (n := 95) 70 (indexFromSlice (0 : Fin ((25 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row070From000[(indexAfter (n := 95) 70 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row070From000Slice0 : ∀ j : Fin (indexSliceWidth 25 (0 : Fin ((25 + 15) / 16))),
    Row070From000Claim (indexAfter (n := 95) 70 (indexFromSlice (0 : Fin ((25 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row070From000Slice0Cell0
  · exact Row070From000Slice0Cell1
  · exact Row070From000Slice0Cell2
  · exact Row070From000Slice0Cell3
  · exact Row070From000Slice0Cell4
  · exact Row070From000Slice0Cell5
  · exact Row070From000Slice0Cell6
  · exact Row070From000Slice0Cell7
  · exact Row070From000Slice0Cell8
  · exact Row070From000Slice0Cell9
  · exact Row070From000Slice0Cell10
  · exact Row070From000Slice0Cell11
  · exact Row070From000Slice0Cell12
  · exact Row070From000Slice0Cell13
  · exact Row070From000Slice0Cell14
  · exact Row070From000Slice0Cell15

theorem Row070From000Slice1Cell0 : Row070From000Claim (indexAfter (n := 95) 70 (indexFromSlice
    (1 : Fin ((25 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 70) (Row070From000Column (indexAfter
    (n := 95) 70 (indexFromSlice (1 : Fin ((25 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template223
      (Row070From000Witnesses[(indexAfter (n := 95) 70 (indexFromSlice (1 : Fin ((25 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row070From000[(indexAfter (n := 95) 70 (indexFromSlice (1 : Fin ((25 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row070From000Slice1Cell1 : Row070From000Claim (indexAfter (n := 95) 70 (indexFromSlice
    (1 : Fin ((25 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 70) (Row070From000Column (indexAfter
    (n := 95) 70 (indexFromSlice (1 : Fin ((25 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template223
      (Row070From000Witnesses[(indexAfter (n := 95) 70 (indexFromSlice (1 : Fin ((25 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row070From000[(indexAfter (n := 95) 70 (indexFromSlice (1 : Fin ((25 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row070From000Slice1Cell2 : Row070From000Claim (indexAfter (n := 95) 70 (indexFromSlice
    (1 : Fin ((25 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 70) (Row070From000Column (indexAfter
    (n := 95) 70 (indexFromSlice (1 : Fin ((25 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template223
      (Row070From000Witnesses[(indexAfter (n := 95) 70 (indexFromSlice (1 : Fin ((25 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row070From000[(indexAfter (n := 95) 70 (indexFromSlice (1 : Fin ((25 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row070From000Slice1Cell3 : Row070From000Claim (indexAfter (n := 95) 70 (indexFromSlice
    (1 : Fin ((25 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 70) (Row070From000Column (indexAfter
    (n := 95) 70 (indexFromSlice (1 : Fin ((25 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template223
      (Row070From000Witnesses[(indexAfter (n := 95) 70 (indexFromSlice (1 : Fin ((25 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row070From000[(indexAfter (n := 95) 70 (indexFromSlice (1 : Fin ((25 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row070From000Slice1Cell4 : Row070From000Claim (indexAfter (n := 95) 70 (indexFromSlice
    (1 : Fin ((25 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 70) (Row070From000Column (indexAfter
    (n := 95) 70 (indexFromSlice (1 : Fin ((25 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template223
      (Row070From000Witnesses[(indexAfter (n := 95) 70 (indexFromSlice (1 : Fin ((25 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row070From000[(indexAfter (n := 95) 70 (indexFromSlice (1 : Fin ((25 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row070From000Slice1Cell5 : Row070From000Claim (indexAfter (n := 95) 70 (indexFromSlice
    (1 : Fin ((25 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 70) (Row070From000Column (indexAfter
    (n := 95) 70 (indexFromSlice (1 : Fin ((25 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template223
      (Row070From000Witnesses[(indexAfter (n := 95) 70 (indexFromSlice (1 : Fin ((25 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row070From000[(indexAfter (n := 95) 70 (indexFromSlice (1 : Fin ((25 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row070From000Slice1Cell6 : Row070From000Claim (indexAfter (n := 95) 70 (indexFromSlice
    (1 : Fin ((25 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 70) (Row070From000Column (indexAfter
    (n := 95) 70 (indexFromSlice (1 : Fin ((25 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template224
      (Row070From000Witnesses[(indexAfter (n := 95) 70 (indexFromSlice (1 : Fin ((25 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row070From000[(indexAfter (n := 95) 70 (indexFromSlice (1 : Fin ((25 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row070From000Slice1Cell7 : Row070From000Claim (indexAfter (n := 95) 70 (indexFromSlice
    (1 : Fin ((25 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 70) (Row070From000Column (indexAfter
    (n := 95) 70 (indexFromSlice (1 : Fin ((25 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template224
      (Row070From000Witnesses[(indexAfter (n := 95) 70 (indexFromSlice (1 : Fin ((25 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row070From000[(indexAfter (n := 95) 70 (indexFromSlice (1 : Fin ((25 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row070From000Slice1Cell8 : Row070From000Claim (indexAfter (n := 95) 70 (indexFromSlice
    (1 : Fin ((25 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 70) (Row070From000Column (indexAfter
    (n := 95) 70 (indexFromSlice (1 : Fin ((25 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template224
      (Row070From000Witnesses[(indexAfter (n := 95) 70 (indexFromSlice (1 : Fin ((25 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row070From000[(indexAfter (n := 95) 70 (indexFromSlice (1 : Fin ((25 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row070From000Slice1 : ∀ j : Fin (indexSliceWidth 25 (1 : Fin ((25 + 15) / 16))),
    Row070From000Claim (indexAfter (n := 95) 70 (indexFromSlice (1 : Fin ((25 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row070From000Slice1Cell0
  · exact Row070From000Slice1Cell1
  · exact Row070From000Slice1Cell2
  · exact Row070From000Slice1Cell3
  · exact Row070From000Slice1Cell4
  · exact Row070From000Slice1Cell5
  · exact Row070From000Slice1Cell6
  · exact Row070From000Slice1Cell7
  · exact Row070From000Slice1Cell8

theorem Row070From000Tail : ∀ j : Fin 25, Row070From000Claim (indexAfter (n := 95) 70 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row070From000Slice0
  · exact Row070From000Slice1

theorem Row070From000Check : ∀ j : Fin 95, 70 ≤ j.val + 0 → Row070From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 70) Row070From000Tail j hupper


theorem Row070From000OK (j : Fin 95) (hupper : 70 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 70).val] = some F ∧
      decodeFlag root block.flags[(Row070From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row070From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row070From000Check j hupper)



/-- The pattern keys and flag relabelings for row 071 starting at column 000. -/
noncomputable def Row071From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v04325 v06663;v04343 v0\
    6690;v07758 v10489;v07818 v10510;v07790 v10482;v07811 v10524;v07726 v10419;v07797 v10496;v0671\
    7 v09231;v06669 v09225;v06723 v09266;v06736 v09252;v06669 v09185;v06723 v09238;v10538 v11435;v\
    10559 v11402;v10482 v11429;v10566 v11449;v10552 v11368;v10426 v11282;v10545 v11321;v01310;v012\
    94;v01352"

/-- The serialization and relabeling witnesses for row 071 from column 000. -/
noncomputable def Row071From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v04325/EN.Certificate.R\
    eplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove309 v06663/EN.Certi\
    ficate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove601;v04343/\
    EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove30\
    8 v06690/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.ma\
    skMove601;v07758/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0002.maskMove311 v10489/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0004.maskMove603;v07818/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0002.maskMove311 v10510/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0004.maskMove603;v07790/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0002.maskMove310 v10482/EN.Certificate.ReplayGluingRows.Block\
    324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove603;v07811/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove311 v10524/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove603;v07726/EN.Certificat\
    e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove311 v10419/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove603;v077\
    97/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove\
    311 v10496/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.\
    maskMove603;v06717/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0002.maskMove314 v09231/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
    kMoves.Part0004.maskMove607;v06669/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
    6c6e.MaskMoves.Part0002.maskMove314 v09225/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
    c2abe0806c6e.MaskMoves.Part0004.maskMove606;v06723/EN.Certificate.ReplayGluingRows.Block324.Sh\
    aredRowsc2abe0806c6e.MaskMoves.Part0002.maskMove314 v09266/EN.Certificate.ReplayGluingRows.Blo\
    ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove607;v06736/EN.Certificate.ReplayGluing\
    Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove314 v09252/EN.Certificate.Repl\
    ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove607;v06669/EN.Certific\
    ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove315 v09185/EN.\
    Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove607;v0\
    6723/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMo\
    ve315 v09238/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
    4.maskMove607;v10538/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
    .Part0002.maskMove318 v11435/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
    askMoves.Part0004.maskMove611;v10559/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0002.maskMove318 v11402/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
    wsc2abe0806c6e.MaskMoves.Part0004.maskMove611;v10482/EN.Certificate.ReplayGluingRows.Block324.\
    SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove318 v11429/EN.Certificate.ReplayGluingRows.B\
    lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove610;v10566/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove318 v11449/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove611;v10552/EN.Certif\
    icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove318 v11368/E\
    N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove610;\
    v10426/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.mask\
    Move318 v11282/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
    004.maskMove611;v10545/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
    es.Part0002.maskMove318 v11321/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
    .MaskMoves.Part0004.maskMove611;v01310/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
    e0806c6e.MaskMoves.Part0000.maskMove33;v01294/EN.Certificate.ReplayGluingRows.Block324.SharedR\
    owsc2abe0806c6e.MaskMoves.Part0000.maskMove32;v01352/EN.Certificate.ReplayGluingRows.Block324.\
    SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove33"

/-- The block column at an offset from column 000 in row 071. -/
noncomputable def Row071From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 071 from column 000. -/
abbrev Row071From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 71) (Row071From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row071From000Witnesses[j.val]?.getD []) (Row071From000[j.val]?.getD ([], [])).1 = true

theorem Row071From000Slice0Cell0 : Row071From000Claim (indexAfter (n := 95) 71 (indexFromSlice
    (0 : Fin ((24 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 71) (Row071From000Column (indexAfter
    (n := 95) 71 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template220
      (Row071From000Witnesses[(indexAfter (n := 95) 71 (indexFromSlice (0 : Fin ((24 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row071From000[(indexAfter (n := 95) 71 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row071From000Slice0Cell1 : Row071From000Claim (indexAfter (n := 95) 71 (indexFromSlice
    (0 : Fin ((24 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 71) (Row071From000Column (indexAfter
    (n := 95) 71 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template220
      (Row071From000Witnesses[(indexAfter (n := 95) 71 (indexFromSlice (0 : Fin ((24 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row071From000[(indexAfter (n := 95) 71 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row071From000Slice0Cell2 : Row071From000Claim (indexAfter (n := 95) 71 (indexFromSlice
    (0 : Fin ((24 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 71) (Row071From000Column (indexAfter
    (n := 95) 71 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template221
      (Row071From000Witnesses[(indexAfter (n := 95) 71 (indexFromSlice (0 : Fin ((24 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row071From000[(indexAfter (n := 95) 71 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row071From000Slice0Cell3 : Row071From000Claim (indexAfter (n := 95) 71 (indexFromSlice
    (0 : Fin ((24 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 71) (Row071From000Column (indexAfter
    (n := 95) 71 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template221
      (Row071From000Witnesses[(indexAfter (n := 95) 71 (indexFromSlice (0 : Fin ((24 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row071From000[(indexAfter (n := 95) 71 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row071From000Slice0Cell4 : Row071From000Claim (indexAfter (n := 95) 71 (indexFromSlice
    (0 : Fin ((24 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 71) (Row071From000Column (indexAfter
    (n := 95) 71 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template221
      (Row071From000Witnesses[(indexAfter (n := 95) 71 (indexFromSlice (0 : Fin ((24 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row071From000[(indexAfter (n := 95) 71 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row071From000Slice0Cell5 : Row071From000Claim (indexAfter (n := 95) 71 (indexFromSlice
    (0 : Fin ((24 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 71) (Row071From000Column (indexAfter
    (n := 95) 71 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template221
      (Row071From000Witnesses[(indexAfter (n := 95) 71 (indexFromSlice (0 : Fin ((24 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row071From000[(indexAfter (n := 95) 71 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row071From000Slice0Cell6 : Row071From000Claim (indexAfter (n := 95) 71 (indexFromSlice
    (0 : Fin ((24 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 71) (Row071From000Column (indexAfter
    (n := 95) 71 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template221
      (Row071From000Witnesses[(indexAfter (n := 95) 71 (indexFromSlice (0 : Fin ((24 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row071From000[(indexAfter (n := 95) 71 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row071From000Slice0Cell7 : Row071From000Claim (indexAfter (n := 95) 71 (indexFromSlice
    (0 : Fin ((24 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 71) (Row071From000Column (indexAfter
    (n := 95) 71 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template221
      (Row071From000Witnesses[(indexAfter (n := 95) 71 (indexFromSlice (0 : Fin ((24 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row071From000[(indexAfter (n := 95) 71 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row071From000Slice0Cell8 : Row071From000Claim (indexAfter (n := 95) 71 (indexFromSlice
    (0 : Fin ((24 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 71) (Row071From000Column (indexAfter
    (n := 95) 71 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template222
      (Row071From000Witnesses[(indexAfter (n := 95) 71 (indexFromSlice (0 : Fin ((24 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row071From000[(indexAfter (n := 95) 71 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row071From000Slice0Cell9 : Row071From000Claim (indexAfter (n := 95) 71 (indexFromSlice
    (0 : Fin ((24 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 71) (Row071From000Column (indexAfter
    (n := 95) 71 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template222
      (Row071From000Witnesses[(indexAfter (n := 95) 71 (indexFromSlice (0 : Fin ((24 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row071From000[(indexAfter (n := 95) 71 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row071From000Slice0Cell10 : Row071From000Claim (indexAfter (n := 95) 71 (indexFromSlice
    (0 : Fin ((24 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 71) (Row071From000Column (indexAfter
    (n := 95) 71 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template222
      (Row071From000Witnesses[(indexAfter (n := 95) 71 (indexFromSlice (0 : Fin ((24 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row071From000[(indexAfter (n := 95) 71 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row071From000Slice0Cell11 : Row071From000Claim (indexAfter (n := 95) 71 (indexFromSlice
    (0 : Fin ((24 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 71) (Row071From000Column (indexAfter
    (n := 95) 71 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template222
      (Row071From000Witnesses[(indexAfter (n := 95) 71 (indexFromSlice (0 : Fin ((24 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row071From000[(indexAfter (n := 95) 71 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row071From000Slice0Cell12 : Row071From000Claim (indexAfter (n := 95) 71 (indexFromSlice
    (0 : Fin ((24 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 71) (Row071From000Column (indexAfter
    (n := 95) 71 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template222
      (Row071From000Witnesses[(indexAfter (n := 95) 71 (indexFromSlice (0 : Fin ((24 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row071From000[(indexAfter (n := 95) 71 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row071From000Slice0Cell13 : Row071From000Claim (indexAfter (n := 95) 71 (indexFromSlice
    (0 : Fin ((24 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 71) (Row071From000Column (indexAfter
    (n := 95) 71 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template222
      (Row071From000Witnesses[(indexAfter (n := 95) 71 (indexFromSlice (0 : Fin ((24 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row071From000[(indexAfter (n := 95) 71 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row071From000Slice0Cell14 : Row071From000Claim (indexAfter (n := 95) 71 (indexFromSlice
    (0 : Fin ((24 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 71) (Row071From000Column (indexAfter
    (n := 95) 71 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template223
      (Row071From000Witnesses[(indexAfter (n := 95) 71 (indexFromSlice (0 : Fin ((24 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row071From000[(indexAfter (n := 95) 71 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row071From000Slice0Cell15 : Row071From000Claim (indexAfter (n := 95) 71 (indexFromSlice
    (0 : Fin ((24 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 71) (Row071From000Column (indexAfter
    (n := 95) 71 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template223
      (Row071From000Witnesses[(indexAfter (n := 95) 71 (indexFromSlice (0 : Fin ((24 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row071From000[(indexAfter (n := 95) 71 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row071From000Slice0 : ∀ j : Fin (indexSliceWidth 24 (0 : Fin ((24 + 15) / 16))),
    Row071From000Claim (indexAfter (n := 95) 71 (indexFromSlice (0 : Fin ((24 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row071From000Slice0Cell0
  · exact Row071From000Slice0Cell1
  · exact Row071From000Slice0Cell2
  · exact Row071From000Slice0Cell3
  · exact Row071From000Slice0Cell4
  · exact Row071From000Slice0Cell5
  · exact Row071From000Slice0Cell6
  · exact Row071From000Slice0Cell7
  · exact Row071From000Slice0Cell8
  · exact Row071From000Slice0Cell9
  · exact Row071From000Slice0Cell10
  · exact Row071From000Slice0Cell11
  · exact Row071From000Slice0Cell12
  · exact Row071From000Slice0Cell13
  · exact Row071From000Slice0Cell14
  · exact Row071From000Slice0Cell15

theorem Row071From000Slice1Cell0 : Row071From000Claim (indexAfter (n := 95) 71 (indexFromSlice
    (1 : Fin ((24 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 71) (Row071From000Column (indexAfter
    (n := 95) 71 (indexFromSlice (1 : Fin ((24 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template223
      (Row071From000Witnesses[(indexAfter (n := 95) 71 (indexFromSlice (1 : Fin ((24 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row071From000[(indexAfter (n := 95) 71 (indexFromSlice (1 : Fin ((24 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row071From000Slice1Cell1 : Row071From000Claim (indexAfter (n := 95) 71 (indexFromSlice
    (1 : Fin ((24 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 71) (Row071From000Column (indexAfter
    (n := 95) 71 (indexFromSlice (1 : Fin ((24 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template223
      (Row071From000Witnesses[(indexAfter (n := 95) 71 (indexFromSlice (1 : Fin ((24 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row071From000[(indexAfter (n := 95) 71 (indexFromSlice (1 : Fin ((24 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row071From000Slice1Cell2 : Row071From000Claim (indexAfter (n := 95) 71 (indexFromSlice
    (1 : Fin ((24 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 71) (Row071From000Column (indexAfter
    (n := 95) 71 (indexFromSlice (1 : Fin ((24 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template223
      (Row071From000Witnesses[(indexAfter (n := 95) 71 (indexFromSlice (1 : Fin ((24 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row071From000[(indexAfter (n := 95) 71 (indexFromSlice (1 : Fin ((24 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row071From000Slice1Cell3 : Row071From000Claim (indexAfter (n := 95) 71 (indexFromSlice
    (1 : Fin ((24 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 71) (Row071From000Column (indexAfter
    (n := 95) 71 (indexFromSlice (1 : Fin ((24 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template223
      (Row071From000Witnesses[(indexAfter (n := 95) 71 (indexFromSlice (1 : Fin ((24 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row071From000[(indexAfter (n := 95) 71 (indexFromSlice (1 : Fin ((24 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row071From000Slice1Cell4 : Row071From000Claim (indexAfter (n := 95) 71 (indexFromSlice
    (1 : Fin ((24 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 71) (Row071From000Column (indexAfter
    (n := 95) 71 (indexFromSlice (1 : Fin ((24 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template223
      (Row071From000Witnesses[(indexAfter (n := 95) 71 (indexFromSlice (1 : Fin ((24 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row071From000[(indexAfter (n := 95) 71 (indexFromSlice (1 : Fin ((24 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row071From000Slice1Cell5 : Row071From000Claim (indexAfter (n := 95) 71 (indexFromSlice
    (1 : Fin ((24 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 71) (Row071From000Column (indexAfter
    (n := 95) 71 (indexFromSlice (1 : Fin ((24 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template224
      (Row071From000Witnesses[(indexAfter (n := 95) 71 (indexFromSlice (1 : Fin ((24 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row071From000[(indexAfter (n := 95) 71 (indexFromSlice (1 : Fin ((24 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row071From000Slice1Cell6 : Row071From000Claim (indexAfter (n := 95) 71 (indexFromSlice
    (1 : Fin ((24 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 71) (Row071From000Column (indexAfter
    (n := 95) 71 (indexFromSlice (1 : Fin ((24 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template224
      (Row071From000Witnesses[(indexAfter (n := 95) 71 (indexFromSlice (1 : Fin ((24 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row071From000[(indexAfter (n := 95) 71 (indexFromSlice (1 : Fin ((24 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row071From000Slice1Cell7 : Row071From000Claim (indexAfter (n := 95) 71 (indexFromSlice
    (1 : Fin ((24 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 71) (Row071From000Column (indexAfter
    (n := 95) 71 (indexFromSlice (1 : Fin ((24 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template224
      (Row071From000Witnesses[(indexAfter (n := 95) 71 (indexFromSlice (1 : Fin ((24 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row071From000[(indexAfter (n := 95) 71 (indexFromSlice (1 : Fin ((24 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row071From000Slice1 : ∀ j : Fin (indexSliceWidth 24 (1 : Fin ((24 + 15) / 16))),
    Row071From000Claim (indexAfter (n := 95) 71 (indexFromSlice (1 : Fin ((24 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row071From000Slice1Cell0
  · exact Row071From000Slice1Cell1
  · exact Row071From000Slice1Cell2
  · exact Row071From000Slice1Cell3
  · exact Row071From000Slice1Cell4
  · exact Row071From000Slice1Cell5
  · exact Row071From000Slice1Cell6
  · exact Row071From000Slice1Cell7

theorem Row071From000Tail : ∀ j : Fin 24, Row071From000Claim (indexAfter (n := 95) 71 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row071From000Slice0
  · exact Row071From000Slice1

theorem Row071From000Check : ∀ j : Fin 95, 71 ≤ j.val + 0 → Row071From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 71) Row071From000Tail j hupper


theorem Row071From000OK (j : Fin 95) (hupper : 71 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 71).val] = some F ∧
      decodeFlag root block.flags[(Row071From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row071From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row071From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block324.Rows064From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block324.Rows072From000

open EN.Certificate.ReplayGluingRows.Block324
    EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e



/-- The pattern keys and flag relabelings for row 072 starting at column 000. -/
noncomputable def Row072From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v04367 v06774;v07771 v\
    10608;v07857 v10692;v07811 v10566;v07850 v10713;v07739 v10461;v07831 v10643;v06755 v09292;v066\
    97 v09266;v06780 v09353;v06800 v09339;v06697 v09211;v06780 v09312;v10615 v11462;v10699 v11415;\
    v10524 v11449;v10713 v11476;v10678 v11389;v10468 v11295;v10650 v11334;v01389;v01352;v01431"

/-- The serialization and relabeling witnesses for row 072 from column 000. -/
noncomputable def Row072From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v04367/EN.Certificate.\
    ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove309 v06774/EN.Cert\
    ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove601;v07771\
    /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove31\
    1 v10608/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.ma\
    skMove603;v07857/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0002.maskMove311 v10692/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0004.maskMove603;v07811/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0002.maskMove310 v10566/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0004.maskMove603;v07850/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0002.maskMove310 v10713/EN.Certificate.ReplayGluingRows.Block\
    324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove603;v07739/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove311 v10461/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove603;v07831/EN.Certificat\
    e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove311 v10643/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove603;v067\
    55/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove\
    314 v09292/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.\
    maskMove607;v06697/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0002.maskMove314 v09266/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
    kMoves.Part0004.maskMove606;v06780/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
    6c6e.MaskMoves.Part0002.maskMove314 v09353/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
    c2abe0806c6e.MaskMoves.Part0004.maskMove606;v06800/EN.Certificate.ReplayGluingRows.Block324.Sh\
    aredRowsc2abe0806c6e.MaskMoves.Part0002.maskMove314 v09339/EN.Certificate.ReplayGluingRows.Blo\
    ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove606;v06697/EN.Certificate.ReplayGluing\
    Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove315 v09211/EN.Certificate.Repl\
    ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove607;v06780/EN.Certific\
    ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove315 v09312/EN.\
    Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove607;v1\
    0615/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMo\
    ve318 v11462/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
    4.maskMove611;v10699/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
    .Part0002.maskMove318 v11415/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
    askMoves.Part0004.maskMove611;v10524/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0002.maskMove318 v11449/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
    wsc2abe0806c6e.MaskMoves.Part0004.maskMove610;v10713/EN.Certificate.ReplayGluingRows.Block324.\
    SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove318 v11476/EN.Certificate.ReplayGluingRows.B\
    lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove610;v10678/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove318 v11389/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove610;v10468/EN.Certif\
    icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove318 v11295/E\
    N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove611;\
    v10650/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.mask\
    Move318 v11334/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
    004.maskMove611;v01389/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
    es.Part0000.maskMove33;v01352/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.\
    MaskMoves.Part0000.maskMove32;v01431/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0000.maskMove32"

/-- The block column at an offset from column 000 in row 072. -/
noncomputable def Row072From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 072 from column 000. -/
abbrev Row072From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 72) (Row072From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row072From000Witnesses[j.val]?.getD []) (Row072From000[j.val]?.getD ([], [])).1 = true

theorem Row072From000Slice0Cell0 : Row072From000Claim (indexAfter (n := 95) 72 (indexFromSlice
    (0 : Fin ((23 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 72) (Row072From000Column (indexAfter
    (n := 95) 72 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template220
      (Row072From000Witnesses[(indexAfter (n := 95) 72 (indexFromSlice (0 : Fin ((23 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row072From000[(indexAfter (n := 95) 72 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row072From000Slice0Cell1 : Row072From000Claim (indexAfter (n := 95) 72 (indexFromSlice
    (0 : Fin ((23 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 72) (Row072From000Column (indexAfter
    (n := 95) 72 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template221
      (Row072From000Witnesses[(indexAfter (n := 95) 72 (indexFromSlice (0 : Fin ((23 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row072From000[(indexAfter (n := 95) 72 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row072From000Slice0Cell2 : Row072From000Claim (indexAfter (n := 95) 72 (indexFromSlice
    (0 : Fin ((23 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 72) (Row072From000Column (indexAfter
    (n := 95) 72 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template221
      (Row072From000Witnesses[(indexAfter (n := 95) 72 (indexFromSlice (0 : Fin ((23 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row072From000[(indexAfter (n := 95) 72 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row072From000Slice0Cell3 : Row072From000Claim (indexAfter (n := 95) 72 (indexFromSlice
    (0 : Fin ((23 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 72) (Row072From000Column (indexAfter
    (n := 95) 72 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template221
      (Row072From000Witnesses[(indexAfter (n := 95) 72 (indexFromSlice (0 : Fin ((23 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row072From000[(indexAfter (n := 95) 72 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row072From000Slice0Cell4 : Row072From000Claim (indexAfter (n := 95) 72 (indexFromSlice
    (0 : Fin ((23 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 72) (Row072From000Column (indexAfter
    (n := 95) 72 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template221
      (Row072From000Witnesses[(indexAfter (n := 95) 72 (indexFromSlice (0 : Fin ((23 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row072From000[(indexAfter (n := 95) 72 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row072From000Slice0Cell5 : Row072From000Claim (indexAfter (n := 95) 72 (indexFromSlice
    (0 : Fin ((23 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 72) (Row072From000Column (indexAfter
    (n := 95) 72 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template221
      (Row072From000Witnesses[(indexAfter (n := 95) 72 (indexFromSlice (0 : Fin ((23 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row072From000[(indexAfter (n := 95) 72 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row072From000Slice0Cell6 : Row072From000Claim (indexAfter (n := 95) 72 (indexFromSlice
    (0 : Fin ((23 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 72) (Row072From000Column (indexAfter
    (n := 95) 72 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template221
      (Row072From000Witnesses[(indexAfter (n := 95) 72 (indexFromSlice (0 : Fin ((23 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row072From000[(indexAfter (n := 95) 72 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row072From000Slice0Cell7 : Row072From000Claim (indexAfter (n := 95) 72 (indexFromSlice
    (0 : Fin ((23 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 72) (Row072From000Column (indexAfter
    (n := 95) 72 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template222
      (Row072From000Witnesses[(indexAfter (n := 95) 72 (indexFromSlice (0 : Fin ((23 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row072From000[(indexAfter (n := 95) 72 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row072From000Slice0Cell8 : Row072From000Claim (indexAfter (n := 95) 72 (indexFromSlice
    (0 : Fin ((23 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 72) (Row072From000Column (indexAfter
    (n := 95) 72 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template222
      (Row072From000Witnesses[(indexAfter (n := 95) 72 (indexFromSlice (0 : Fin ((23 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row072From000[(indexAfter (n := 95) 72 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row072From000Slice0Cell9 : Row072From000Claim (indexAfter (n := 95) 72 (indexFromSlice
    (0 : Fin ((23 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 72) (Row072From000Column (indexAfter
    (n := 95) 72 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template222
      (Row072From000Witnesses[(indexAfter (n := 95) 72 (indexFromSlice (0 : Fin ((23 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row072From000[(indexAfter (n := 95) 72 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row072From000Slice0Cell10 : Row072From000Claim (indexAfter (n := 95) 72 (indexFromSlice
    (0 : Fin ((23 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 72) (Row072From000Column (indexAfter
    (n := 95) 72 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template222
      (Row072From000Witnesses[(indexAfter (n := 95) 72 (indexFromSlice (0 : Fin ((23 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row072From000[(indexAfter (n := 95) 72 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row072From000Slice0Cell11 : Row072From000Claim (indexAfter (n := 95) 72 (indexFromSlice
    (0 : Fin ((23 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 72) (Row072From000Column (indexAfter
    (n := 95) 72 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template222
      (Row072From000Witnesses[(indexAfter (n := 95) 72 (indexFromSlice (0 : Fin ((23 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row072From000[(indexAfter (n := 95) 72 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row072From000Slice0Cell12 : Row072From000Claim (indexAfter (n := 95) 72 (indexFromSlice
    (0 : Fin ((23 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 72) (Row072From000Column (indexAfter
    (n := 95) 72 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template222
      (Row072From000Witnesses[(indexAfter (n := 95) 72 (indexFromSlice (0 : Fin ((23 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row072From000[(indexAfter (n := 95) 72 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row072From000Slice0Cell13 : Row072From000Claim (indexAfter (n := 95) 72 (indexFromSlice
    (0 : Fin ((23 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 72) (Row072From000Column (indexAfter
    (n := 95) 72 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template223
      (Row072From000Witnesses[(indexAfter (n := 95) 72 (indexFromSlice (0 : Fin ((23 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row072From000[(indexAfter (n := 95) 72 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row072From000Slice0Cell14 : Row072From000Claim (indexAfter (n := 95) 72 (indexFromSlice
    (0 : Fin ((23 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 72) (Row072From000Column (indexAfter
    (n := 95) 72 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template223
      (Row072From000Witnesses[(indexAfter (n := 95) 72 (indexFromSlice (0 : Fin ((23 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row072From000[(indexAfter (n := 95) 72 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row072From000Slice0Cell15 : Row072From000Claim (indexAfter (n := 95) 72 (indexFromSlice
    (0 : Fin ((23 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 72) (Row072From000Column (indexAfter
    (n := 95) 72 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template223
      (Row072From000Witnesses[(indexAfter (n := 95) 72 (indexFromSlice (0 : Fin ((23 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row072From000[(indexAfter (n := 95) 72 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row072From000Slice0 : ∀ j : Fin (indexSliceWidth 23 (0 : Fin ((23 + 15) / 16))),
    Row072From000Claim (indexAfter (n := 95) 72 (indexFromSlice (0 : Fin ((23 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row072From000Slice0Cell0
  · exact Row072From000Slice0Cell1
  · exact Row072From000Slice0Cell2
  · exact Row072From000Slice0Cell3
  · exact Row072From000Slice0Cell4
  · exact Row072From000Slice0Cell5
  · exact Row072From000Slice0Cell6
  · exact Row072From000Slice0Cell7
  · exact Row072From000Slice0Cell8
  · exact Row072From000Slice0Cell9
  · exact Row072From000Slice0Cell10
  · exact Row072From000Slice0Cell11
  · exact Row072From000Slice0Cell12
  · exact Row072From000Slice0Cell13
  · exact Row072From000Slice0Cell14
  · exact Row072From000Slice0Cell15

theorem Row072From000Slice1Cell0 : Row072From000Claim (indexAfter (n := 95) 72 (indexFromSlice
    (1 : Fin ((23 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 72) (Row072From000Column (indexAfter
    (n := 95) 72 (indexFromSlice (1 : Fin ((23 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template223
      (Row072From000Witnesses[(indexAfter (n := 95) 72 (indexFromSlice (1 : Fin ((23 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row072From000[(indexAfter (n := 95) 72 (indexFromSlice (1 : Fin ((23 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row072From000Slice1Cell1 : Row072From000Claim (indexAfter (n := 95) 72 (indexFromSlice
    (1 : Fin ((23 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 72) (Row072From000Column (indexAfter
    (n := 95) 72 (indexFromSlice (1 : Fin ((23 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template223
      (Row072From000Witnesses[(indexAfter (n := 95) 72 (indexFromSlice (1 : Fin ((23 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row072From000[(indexAfter (n := 95) 72 (indexFromSlice (1 : Fin ((23 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row072From000Slice1Cell2 : Row072From000Claim (indexAfter (n := 95) 72 (indexFromSlice
    (1 : Fin ((23 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 72) (Row072From000Column (indexAfter
    (n := 95) 72 (indexFromSlice (1 : Fin ((23 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template223
      (Row072From000Witnesses[(indexAfter (n := 95) 72 (indexFromSlice (1 : Fin ((23 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row072From000[(indexAfter (n := 95) 72 (indexFromSlice (1 : Fin ((23 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row072From000Slice1Cell3 : Row072From000Claim (indexAfter (n := 95) 72 (indexFromSlice
    (1 : Fin ((23 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 72) (Row072From000Column (indexAfter
    (n := 95) 72 (indexFromSlice (1 : Fin ((23 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template223
      (Row072From000Witnesses[(indexAfter (n := 95) 72 (indexFromSlice (1 : Fin ((23 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row072From000[(indexAfter (n := 95) 72 (indexFromSlice (1 : Fin ((23 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row072From000Slice1Cell4 : Row072From000Claim (indexAfter (n := 95) 72 (indexFromSlice
    (1 : Fin ((23 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 72) (Row072From000Column (indexAfter
    (n := 95) 72 (indexFromSlice (1 : Fin ((23 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template224
      (Row072From000Witnesses[(indexAfter (n := 95) 72 (indexFromSlice (1 : Fin ((23 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row072From000[(indexAfter (n := 95) 72 (indexFromSlice (1 : Fin ((23 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row072From000Slice1Cell5 : Row072From000Claim (indexAfter (n := 95) 72 (indexFromSlice
    (1 : Fin ((23 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 72) (Row072From000Column (indexAfter
    (n := 95) 72 (indexFromSlice (1 : Fin ((23 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template224
      (Row072From000Witnesses[(indexAfter (n := 95) 72 (indexFromSlice (1 : Fin ((23 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row072From000[(indexAfter (n := 95) 72 (indexFromSlice (1 : Fin ((23 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row072From000Slice1Cell6 : Row072From000Claim (indexAfter (n := 95) 72 (indexFromSlice
    (1 : Fin ((23 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 72) (Row072From000Column (indexAfter
    (n := 95) 72 (indexFromSlice (1 : Fin ((23 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template224
      (Row072From000Witnesses[(indexAfter (n := 95) 72 (indexFromSlice (1 : Fin ((23 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row072From000[(indexAfter (n := 95) 72 (indexFromSlice (1 : Fin ((23 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row072From000Slice1 : ∀ j : Fin (indexSliceWidth 23 (1 : Fin ((23 + 15) / 16))),
    Row072From000Claim (indexAfter (n := 95) 72 (indexFromSlice (1 : Fin ((23 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row072From000Slice1Cell0
  · exact Row072From000Slice1Cell1
  · exact Row072From000Slice1Cell2
  · exact Row072From000Slice1Cell3
  · exact Row072From000Slice1Cell4
  · exact Row072From000Slice1Cell5
  · exact Row072From000Slice1Cell6

theorem Row072From000Tail : ∀ j : Fin 23, Row072From000Claim (indexAfter (n := 95) 72 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row072From000Slice0
  · exact Row072From000Slice1

theorem Row072From000Check : ∀ j : Fin 95, 72 ≤ j.val + 0 → Row072From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 72) Row072From000Tail j hupper


theorem Row072From000OK (j : Fin 95) (hupper : 72 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 72).val] = some F ∧
      decodeFlag root block.flags[(Row072From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row072From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row072From000Check j hupper)



/-- The pattern keys and flag relabelings for row 073 starting at column 000. -/
noncomputable def Row073From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11079 v13897;v1\
      1112 v13928;v11092 v13903;v11105 v13916;v11086 v13841;v11099 v13909;v12930 v13770;v1288\
      8 v13730;v12948 v13796;v12955 v13789;v12888 v13676;v12948 v13782;v14782 v15103;v14796 v1\
      5034;v14789 v15077;v14814 v15115;v14802 v15003;v14697 v14928;v14753 v14989;v02718;v02642\
      \x3bv02752"

/-- The serialization and relabeling witnesses for row 073 from column 000. -/
noncomputable def Row073From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11079/EN.Certif\
      icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove312 v1\
      3897/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.\
      maskMove604;v11112/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
      oves.Part0002.maskMove313 v13928/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
      e0806c6e.MaskMoves.Part0004.maskMove605;v11092/EN.Certificate.ReplayGluingRows.Block324.\
      SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove312 v13903/EN.Certificate.ReplayGluing\
      Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove604;v11105/EN.Certificat\
      e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove312 v13916\
      /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.mask\
      Move604;v11086/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
      .Part0002.maskMove313 v13841/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
      6c6e.MaskMoves.Part0004.maskMove605;v11099/EN.Certificate.ReplayGluingRows.Block324.Shar\
      edRowsc2abe0806c6e.MaskMoves.Part0002.maskMove313 v13909/EN.Certificate.ReplayGluingRows\
      .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove605;v12930/EN.Certificate.Re\
      playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove316 v13770/EN.\
      Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove\
      609;v12888/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
      t0002.maskMove316 v13730/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
      .MaskMoves.Part0004.maskMove609;v12948/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
      wsc2abe0806c6e.MaskMoves.Part0002.maskMove316 v13796/EN.Certificate.ReplayGluingRows.Blo\
      ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove609;v12955/EN.Certificate.Replay\
      GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove316 v13789/EN.Cert\
      ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove609;\
      v12888/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
      2.maskMove317 v13676/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
      kMoves.Part0004.maskMove609;v12948/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
      abe0806c6e.MaskMoves.Part0002.maskMove317 v13782/EN.Certificate.ReplayGluingRows.Block32\
      4.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove609;v14782/EN.Certificate.ReplayGlui\
      ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove319 v15103/EN.Certific\
      ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove613;v147\
      96/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.ma\
      skMove319 v15034/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
      es.Part0004.maskMove613;v14789/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
      806c6e.MaskMoves.Part0002.maskMove319 v15077/EN.Certificate.ReplayGluingRows.Block324.Sh\
      aredRowsc2abe0806c6e.MaskMoves.Part0004.maskMove613;v14814/EN.Certificate.ReplayGluingRo\
      ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove319 v15115/EN.Certificate.\
      ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove613;v14802/E\
      N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMo\
      ve320 v15003/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
      art0004.maskMove612;v14697/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
      6e.MaskMoves.Part0002.maskMove319 v14928/EN.Certificate.ReplayGluingRows.Block324.Shared\
      Rowsc2abe0806c6e.MaskMoves.Part0004.maskMove613;v14753/EN.Certificate.ReplayGluingRows.B\
      lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove320 v14989/EN.Certificate.Repl\
      ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove613;v02718/EN.Ce\
      rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove35\
      \x3bv02642/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
      t0000.maskMove35;v02752/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.\
      MaskMoves.Part0000.maskMove35"

/-- The block column at an offset from column 000 in row 073. -/
noncomputable def Row073From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 073 from column 000. -/
abbrev Row073From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 73) (Row073From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row073From000Witnesses[j.val]?.getD []) (Row073From000[j.val]?.getD ([], [])).1 = true

theorem Row073From000Slice0Cell0 : Row073From000Claim (indexAfter (n := 95) 73 (indexFromSlice
    (0 : Fin ((22 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 73) (Row073From000Column (indexAfter
    (n := 95) 73 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template225
      (Row073From000Witnesses[(indexAfter (n := 95) 73 (indexFromSlice (0 : Fin ((22 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row073From000[(indexAfter (n := 95) 73 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row073From000Slice0Cell1 : Row073From000Claim (indexAfter (n := 95) 73 (indexFromSlice
    (0 : Fin ((22 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 73) (Row073From000Column (indexAfter
    (n := 95) 73 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template225
      (Row073From000Witnesses[(indexAfter (n := 95) 73 (indexFromSlice (0 : Fin ((22 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row073From000[(indexAfter (n := 95) 73 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row073From000Slice0Cell2 : Row073From000Claim (indexAfter (n := 95) 73 (indexFromSlice
    (0 : Fin ((22 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 73) (Row073From000Column (indexAfter
    (n := 95) 73 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template225
      (Row073From000Witnesses[(indexAfter (n := 95) 73 (indexFromSlice (0 : Fin ((22 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row073From000[(indexAfter (n := 95) 73 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row073From000Slice0Cell3 : Row073From000Claim (indexAfter (n := 95) 73 (indexFromSlice
    (0 : Fin ((22 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 73) (Row073From000Column (indexAfter
    (n := 95) 73 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template225
      (Row073From000Witnesses[(indexAfter (n := 95) 73 (indexFromSlice (0 : Fin ((22 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row073From000[(indexAfter (n := 95) 73 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row073From000Slice0Cell4 : Row073From000Claim (indexAfter (n := 95) 73 (indexFromSlice
    (0 : Fin ((22 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 73) (Row073From000Column (indexAfter
    (n := 95) 73 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template225
      (Row073From000Witnesses[(indexAfter (n := 95) 73 (indexFromSlice (0 : Fin ((22 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row073From000[(indexAfter (n := 95) 73 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row073From000Slice0Cell5 : Row073From000Claim (indexAfter (n := 95) 73 (indexFromSlice
    (0 : Fin ((22 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 73) (Row073From000Column (indexAfter
    (n := 95) 73 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template225
      (Row073From000Witnesses[(indexAfter (n := 95) 73 (indexFromSlice (0 : Fin ((22 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row073From000[(indexAfter (n := 95) 73 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row073From000Slice0Cell6 : Row073From000Claim (indexAfter (n := 95) 73 (indexFromSlice
    (0 : Fin ((22 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 73) (Row073From000Column (indexAfter
    (n := 95) 73 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template226
      (Row073From000Witnesses[(indexAfter (n := 95) 73 (indexFromSlice (0 : Fin ((22 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row073From000[(indexAfter (n := 95) 73 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row073From000Slice0Cell7 : Row073From000Claim (indexAfter (n := 95) 73 (indexFromSlice
    (0 : Fin ((22 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 73) (Row073From000Column (indexAfter
    (n := 95) 73 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template226
      (Row073From000Witnesses[(indexAfter (n := 95) 73 (indexFromSlice (0 : Fin ((22 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row073From000[(indexAfter (n := 95) 73 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row073From000Slice0Cell8 : Row073From000Claim (indexAfter (n := 95) 73 (indexFromSlice
    (0 : Fin ((22 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 73) (Row073From000Column (indexAfter
    (n := 95) 73 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template226
      (Row073From000Witnesses[(indexAfter (n := 95) 73 (indexFromSlice (0 : Fin ((22 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row073From000[(indexAfter (n := 95) 73 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row073From000Slice0Cell9 : Row073From000Claim (indexAfter (n := 95) 73 (indexFromSlice
    (0 : Fin ((22 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 73) (Row073From000Column (indexAfter
    (n := 95) 73 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template226
      (Row073From000Witnesses[(indexAfter (n := 95) 73 (indexFromSlice (0 : Fin ((22 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row073From000[(indexAfter (n := 95) 73 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row073From000Slice0Cell10 : Row073From000Claim (indexAfter (n := 95) 73 (indexFromSlice
    (0 : Fin ((22 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 73) (Row073From000Column (indexAfter
    (n := 95) 73 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template226
      (Row073From000Witnesses[(indexAfter (n := 95) 73 (indexFromSlice (0 : Fin ((22 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row073From000[(indexAfter (n := 95) 73 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row073From000Slice0Cell11 : Row073From000Claim (indexAfter (n := 95) 73 (indexFromSlice
    (0 : Fin ((22 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 73) (Row073From000Column (indexAfter
    (n := 95) 73 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template226
      (Row073From000Witnesses[(indexAfter (n := 95) 73 (indexFromSlice (0 : Fin ((22 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row073From000[(indexAfter (n := 95) 73 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row073From000Slice0Cell12 : Row073From000Claim (indexAfter (n := 95) 73 (indexFromSlice
    (0 : Fin ((22 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 73) (Row073From000Column (indexAfter
    (n := 95) 73 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template227
      (Row073From000Witnesses[(indexAfter (n := 95) 73 (indexFromSlice (0 : Fin ((22 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row073From000[(indexAfter (n := 95) 73 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row073From000Slice0Cell13 : Row073From000Claim (indexAfter (n := 95) 73 (indexFromSlice
    (0 : Fin ((22 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 73) (Row073From000Column (indexAfter
    (n := 95) 73 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template227
      (Row073From000Witnesses[(indexAfter (n := 95) 73 (indexFromSlice (0 : Fin ((22 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row073From000[(indexAfter (n := 95) 73 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row073From000Slice0Cell14 : Row073From000Claim (indexAfter (n := 95) 73 (indexFromSlice
    (0 : Fin ((22 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 73) (Row073From000Column (indexAfter
    (n := 95) 73 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template227
      (Row073From000Witnesses[(indexAfter (n := 95) 73 (indexFromSlice (0 : Fin ((22 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row073From000[(indexAfter (n := 95) 73 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row073From000Slice0Cell15 : Row073From000Claim (indexAfter (n := 95) 73 (indexFromSlice
    (0 : Fin ((22 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 73) (Row073From000Column (indexAfter
    (n := 95) 73 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template227
      (Row073From000Witnesses[(indexAfter (n := 95) 73 (indexFromSlice (0 : Fin ((22 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row073From000[(indexAfter (n := 95) 73 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row073From000Slice0 : ∀ j : Fin (indexSliceWidth 22 (0 : Fin ((22 + 15) / 16))),
    Row073From000Claim (indexAfter (n := 95) 73 (indexFromSlice (0 : Fin ((22 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row073From000Slice0Cell0
  · exact Row073From000Slice0Cell1
  · exact Row073From000Slice0Cell2
  · exact Row073From000Slice0Cell3
  · exact Row073From000Slice0Cell4
  · exact Row073From000Slice0Cell5
  · exact Row073From000Slice0Cell6
  · exact Row073From000Slice0Cell7
  · exact Row073From000Slice0Cell8
  · exact Row073From000Slice0Cell9
  · exact Row073From000Slice0Cell10
  · exact Row073From000Slice0Cell11
  · exact Row073From000Slice0Cell12
  · exact Row073From000Slice0Cell13
  · exact Row073From000Slice0Cell14
  · exact Row073From000Slice0Cell15

theorem Row073From000Slice1Cell0 : Row073From000Claim (indexAfter (n := 95) 73 (indexFromSlice
    (1 : Fin ((22 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 73) (Row073From000Column (indexAfter
    (n := 95) 73 (indexFromSlice (1 : Fin ((22 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template227
      (Row073From000Witnesses[(indexAfter (n := 95) 73 (indexFromSlice (1 : Fin ((22 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row073From000[(indexAfter (n := 95) 73 (indexFromSlice (1 : Fin ((22 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row073From000Slice1Cell1 : Row073From000Claim (indexAfter (n := 95) 73 (indexFromSlice
    (1 : Fin ((22 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 73) (Row073From000Column (indexAfter
    (n := 95) 73 (indexFromSlice (1 : Fin ((22 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template227
      (Row073From000Witnesses[(indexAfter (n := 95) 73 (indexFromSlice (1 : Fin ((22 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row073From000[(indexAfter (n := 95) 73 (indexFromSlice (1 : Fin ((22 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row073From000Slice1Cell2 : Row073From000Claim (indexAfter (n := 95) 73 (indexFromSlice
    (1 : Fin ((22 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 73) (Row073From000Column (indexAfter
    (n := 95) 73 (indexFromSlice (1 : Fin ((22 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template227
      (Row073From000Witnesses[(indexAfter (n := 95) 73 (indexFromSlice (1 : Fin ((22 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row073From000[(indexAfter (n := 95) 73 (indexFromSlice (1 : Fin ((22 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row073From000Slice1Cell3 : Row073From000Claim (indexAfter (n := 95) 73 (indexFromSlice
    (1 : Fin ((22 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 73) (Row073From000Column (indexAfter
    (n := 95) 73 (indexFromSlice (1 : Fin ((22 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template228
      (Row073From000Witnesses[(indexAfter (n := 95) 73 (indexFromSlice (1 : Fin ((22 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row073From000[(indexAfter (n := 95) 73 (indexFromSlice (1 : Fin ((22 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row073From000Slice1Cell4 : Row073From000Claim (indexAfter (n := 95) 73 (indexFromSlice
    (1 : Fin ((22 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 73) (Row073From000Column (indexAfter
    (n := 95) 73 (indexFromSlice (1 : Fin ((22 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template228
      (Row073From000Witnesses[(indexAfter (n := 95) 73 (indexFromSlice (1 : Fin ((22 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row073From000[(indexAfter (n := 95) 73 (indexFromSlice (1 : Fin ((22 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row073From000Slice1Cell5 : Row073From000Claim (indexAfter (n := 95) 73 (indexFromSlice
    (1 : Fin ((22 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 73) (Row073From000Column (indexAfter
    (n := 95) 73 (indexFromSlice (1 : Fin ((22 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template228
      (Row073From000Witnesses[(indexAfter (n := 95) 73 (indexFromSlice (1 : Fin ((22 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row073From000[(indexAfter (n := 95) 73 (indexFromSlice (1 : Fin ((22 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row073From000Slice1 : ∀ j : Fin (indexSliceWidth 22 (1 : Fin ((22 + 15) / 16))),
    Row073From000Claim (indexAfter (n := 95) 73 (indexFromSlice (1 : Fin ((22 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row073From000Slice1Cell0
  · exact Row073From000Slice1Cell1
  · exact Row073From000Slice1Cell2
  · exact Row073From000Slice1Cell3
  · exact Row073From000Slice1Cell4
  · exact Row073From000Slice1Cell5

theorem Row073From000Tail : ∀ j : Fin 22, Row073From000Claim (indexAfter (n := 95) 73 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row073From000Slice0
  · exact Row073From000Slice1

theorem Row073From000Check : ∀ j : Fin 95, 73 ≤ j.val + 0 → Row073From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 73) Row073From000Tail j hupper


theorem Row073From000OK (j : Fin 95) (hupper : 73 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 73).val] = some F ∧
      decodeFlag root block.flags[(Row073From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row073From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row073From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block324.Rows072From000
end
