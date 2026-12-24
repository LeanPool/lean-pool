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
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Replay.Keys.P027
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Replay.Keys.P026
public import LeanPool.ErdosNesetril.Replay.Keys.P028
public import LeanPool.ErdosNesetril.Replay.Keys.P002

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section

/- ENReplay.Batches.GluingBlock324.B0009 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block324.Rows072From000

open EN.Certificate.ReplayGluingRows.Block324
    EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e



/-- The pattern keys and flag relabelings for row 074 starting at column 000. -/
noncomputable def Row074From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11253 v14047;v1119\
    3 v13960;v11240 v14020;v11167 v13890;v11227 v14001;v12942 v13777;v12902 v13742;v12992 v13796;v\
    12999 v13782;v12902 v13695;v12992 v13789;v14821 v15110;v14845 v15034;v14853 v15089;v14877 v151\
    15;v14813 v14989;v14714 v14942;v14767 v15003;v02739;v02676;v02752"

/-- The serialization and relabeling witnesses for row 074 from column 000. -/
noncomputable def Row074From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11253/EN.Certificat\
    e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove312 v14047/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove604;v111\
    93/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove\
    312 v13960/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.\
    maskMove604;v11240/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0002.maskMove312 v14020/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
    kMoves.Part0004.maskMove604;v11167/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
    6c6e.MaskMoves.Part0002.maskMove313 v13890/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
    c2abe0806c6e.MaskMoves.Part0004.maskMove605;v11227/EN.Certificate.ReplayGluingRows.Block324.Sh\
    aredRowsc2abe0806c6e.MaskMoves.Part0002.maskMove313 v14001/EN.Certificate.ReplayGluingRows.Blo\
    ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove605;v12942/EN.Certificate.ReplayGluing\
    Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove316 v13777/EN.Certificate.Repl\
    ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove609;v12902/EN.Certific\
    ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove316 v13742/EN.\
    Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove609;v1\
    2992/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMo\
    ve316 v13796/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
    4.maskMove608;v12999/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
    .Part0002.maskMove316 v13782/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
    askMoves.Part0004.maskMove608;v12902/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0002.maskMove317 v13695/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
    wsc2abe0806c6e.MaskMoves.Part0004.maskMove609;v12992/EN.Certificate.ReplayGluingRows.Block324.\
    SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove317 v13789/EN.Certificate.ReplayGluingRows.B\
    lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove608;v14821/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove319 v15110/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove613;v14845/EN.Certif\
    icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove320 v15034/E\
    N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove612;\
    v14853/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.mask\
    Move319 v15089/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
    004.maskMove613;v14877/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
    es.Part0002.maskMove320 v15115/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
    .MaskMoves.Part0004.maskMove612;v14813/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
    e0806c6e.MaskMoves.Part0002.maskMove320 v14989/EN.Certificate.ReplayGluingRows.Block324.Shared\
    Rowsc2abe0806c6e.MaskMoves.Part0004.maskMove612;v14714/EN.Certificate.ReplayGluingRows.Block32\
    4.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove320 v14942/EN.Certificate.ReplayGluingRows\
    .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove613;v14767/EN.Certificate.ReplayGl\
    uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove320 v15003/EN.Certificate.\
    ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove613;v02739/EN.Cert\
    ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove35;v02676/\
    EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove35;\
    v02752/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.mask\
    Move34"

/-- The block column at an offset from column 000 in row 074. -/
noncomputable def Row074From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 074 from column 000. -/
abbrev Row074From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 74) (Row074From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row074From000Witnesses[j.val]?.getD []) (Row074From000[j.val]?.getD ([], [])).1 = true

theorem Row074From000Slice0Cell0 : Row074From000Claim (indexAfter (n := 95) 74 (indexFromSlice
    (0 : Fin ((21 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 74) (Row074From000Column (indexAfter
    (n := 95) 74 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template225
      (Row074From000Witnesses[(indexAfter (n := 95) 74 (indexFromSlice (0 : Fin ((21 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row074From000[(indexAfter (n := 95) 74 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row074From000Slice0Cell1 : Row074From000Claim (indexAfter (n := 95) 74 (indexFromSlice
    (0 : Fin ((21 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 74) (Row074From000Column (indexAfter
    (n := 95) 74 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template225
      (Row074From000Witnesses[(indexAfter (n := 95) 74 (indexFromSlice (0 : Fin ((21 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row074From000[(indexAfter (n := 95) 74 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row074From000Slice0Cell2 : Row074From000Claim (indexAfter (n := 95) 74 (indexFromSlice
    (0 : Fin ((21 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 74) (Row074From000Column (indexAfter
    (n := 95) 74 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template225
      (Row074From000Witnesses[(indexAfter (n := 95) 74 (indexFromSlice (0 : Fin ((21 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row074From000[(indexAfter (n := 95) 74 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row074From000Slice0Cell3 : Row074From000Claim (indexAfter (n := 95) 74 (indexFromSlice
    (0 : Fin ((21 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 74) (Row074From000Column (indexAfter
    (n := 95) 74 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template225
      (Row074From000Witnesses[(indexAfter (n := 95) 74 (indexFromSlice (0 : Fin ((21 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row074From000[(indexAfter (n := 95) 74 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row074From000Slice0Cell4 : Row074From000Claim (indexAfter (n := 95) 74 (indexFromSlice
    (0 : Fin ((21 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 74) (Row074From000Column (indexAfter
    (n := 95) 74 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template225
      (Row074From000Witnesses[(indexAfter (n := 95) 74 (indexFromSlice (0 : Fin ((21 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row074From000[(indexAfter (n := 95) 74 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row074From000Slice0Cell5 : Row074From000Claim (indexAfter (n := 95) 74 (indexFromSlice
    (0 : Fin ((21 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 74) (Row074From000Column (indexAfter
    (n := 95) 74 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template226
      (Row074From000Witnesses[(indexAfter (n := 95) 74 (indexFromSlice (0 : Fin ((21 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row074From000[(indexAfter (n := 95) 74 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row074From000Slice0Cell6 : Row074From000Claim (indexAfter (n := 95) 74 (indexFromSlice
    (0 : Fin ((21 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 74) (Row074From000Column (indexAfter
    (n := 95) 74 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template226
      (Row074From000Witnesses[(indexAfter (n := 95) 74 (indexFromSlice (0 : Fin ((21 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row074From000[(indexAfter (n := 95) 74 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row074From000Slice0Cell7 : Row074From000Claim (indexAfter (n := 95) 74 (indexFromSlice
    (0 : Fin ((21 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 74) (Row074From000Column (indexAfter
    (n := 95) 74 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template226
      (Row074From000Witnesses[(indexAfter (n := 95) 74 (indexFromSlice (0 : Fin ((21 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row074From000[(indexAfter (n := 95) 74 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row074From000Slice0Cell8 : Row074From000Claim (indexAfter (n := 95) 74 (indexFromSlice
    (0 : Fin ((21 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 74) (Row074From000Column (indexAfter
    (n := 95) 74 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template226
      (Row074From000Witnesses[(indexAfter (n := 95) 74 (indexFromSlice (0 : Fin ((21 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row074From000[(indexAfter (n := 95) 74 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row074From000Slice0Cell9 : Row074From000Claim (indexAfter (n := 95) 74 (indexFromSlice
    (0 : Fin ((21 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 74) (Row074From000Column (indexAfter
    (n := 95) 74 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template226
      (Row074From000Witnesses[(indexAfter (n := 95) 74 (indexFromSlice (0 : Fin ((21 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row074From000[(indexAfter (n := 95) 74 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row074From000Slice0Cell10 : Row074From000Claim (indexAfter (n := 95) 74 (indexFromSlice
    (0 : Fin ((21 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 74) (Row074From000Column (indexAfter
    (n := 95) 74 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template226
      (Row074From000Witnesses[(indexAfter (n := 95) 74 (indexFromSlice (0 : Fin ((21 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row074From000[(indexAfter (n := 95) 74 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row074From000Slice0Cell11 : Row074From000Claim (indexAfter (n := 95) 74 (indexFromSlice
    (0 : Fin ((21 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 74) (Row074From000Column (indexAfter
    (n := 95) 74 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template227
      (Row074From000Witnesses[(indexAfter (n := 95) 74 (indexFromSlice (0 : Fin ((21 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row074From000[(indexAfter (n := 95) 74 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row074From000Slice0Cell12 : Row074From000Claim (indexAfter (n := 95) 74 (indexFromSlice
    (0 : Fin ((21 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 74) (Row074From000Column (indexAfter
    (n := 95) 74 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template227
      (Row074From000Witnesses[(indexAfter (n := 95) 74 (indexFromSlice (0 : Fin ((21 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row074From000[(indexAfter (n := 95) 74 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row074From000Slice0Cell13 : Row074From000Claim (indexAfter (n := 95) 74 (indexFromSlice
    (0 : Fin ((21 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 74) (Row074From000Column (indexAfter
    (n := 95) 74 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template227
      (Row074From000Witnesses[(indexAfter (n := 95) 74 (indexFromSlice (0 : Fin ((21 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row074From000[(indexAfter (n := 95) 74 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row074From000Slice0Cell14 : Row074From000Claim (indexAfter (n := 95) 74 (indexFromSlice
    (0 : Fin ((21 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 74) (Row074From000Column (indexAfter
    (n := 95) 74 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template227
      (Row074From000Witnesses[(indexAfter (n := 95) 74 (indexFromSlice (0 : Fin ((21 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row074From000[(indexAfter (n := 95) 74 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row074From000Slice0Cell15 : Row074From000Claim (indexAfter (n := 95) 74 (indexFromSlice
    (0 : Fin ((21 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 74) (Row074From000Column (indexAfter
    (n := 95) 74 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template227
      (Row074From000Witnesses[(indexAfter (n := 95) 74 (indexFromSlice (0 : Fin ((21 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row074From000[(indexAfter (n := 95) 74 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row074From000Slice0 : ∀ j : Fin (indexSliceWidth 21 (0 : Fin ((21 + 15) / 16))),
    Row074From000Claim (indexAfter (n := 95) 74 (indexFromSlice (0 : Fin ((21 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row074From000Slice0Cell0
  · exact Row074From000Slice0Cell1
  · exact Row074From000Slice0Cell2
  · exact Row074From000Slice0Cell3
  · exact Row074From000Slice0Cell4
  · exact Row074From000Slice0Cell5
  · exact Row074From000Slice0Cell6
  · exact Row074From000Slice0Cell7
  · exact Row074From000Slice0Cell8
  · exact Row074From000Slice0Cell9
  · exact Row074From000Slice0Cell10
  · exact Row074From000Slice0Cell11
  · exact Row074From000Slice0Cell12
  · exact Row074From000Slice0Cell13
  · exact Row074From000Slice0Cell14
  · exact Row074From000Slice0Cell15

theorem Row074From000Slice1Cell0 : Row074From000Claim (indexAfter (n := 95) 74 (indexFromSlice
    (1 : Fin ((21 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 74) (Row074From000Column (indexAfter
    (n := 95) 74 (indexFromSlice (1 : Fin ((21 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template227
      (Row074From000Witnesses[(indexAfter (n := 95) 74 (indexFromSlice (1 : Fin ((21 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row074From000[(indexAfter (n := 95) 74 (indexFromSlice (1 : Fin ((21 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row074From000Slice1Cell1 : Row074From000Claim (indexAfter (n := 95) 74 (indexFromSlice
    (1 : Fin ((21 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 74) (Row074From000Column (indexAfter
    (n := 95) 74 (indexFromSlice (1 : Fin ((21 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template227
      (Row074From000Witnesses[(indexAfter (n := 95) 74 (indexFromSlice (1 : Fin ((21 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row074From000[(indexAfter (n := 95) 74 (indexFromSlice (1 : Fin ((21 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row074From000Slice1Cell2 : Row074From000Claim (indexAfter (n := 95) 74 (indexFromSlice
    (1 : Fin ((21 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 74) (Row074From000Column (indexAfter
    (n := 95) 74 (indexFromSlice (1 : Fin ((21 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template228
      (Row074From000Witnesses[(indexAfter (n := 95) 74 (indexFromSlice (1 : Fin ((21 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row074From000[(indexAfter (n := 95) 74 (indexFromSlice (1 : Fin ((21 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row074From000Slice1Cell3 : Row074From000Claim (indexAfter (n := 95) 74 (indexFromSlice
    (1 : Fin ((21 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 74) (Row074From000Column (indexAfter
    (n := 95) 74 (indexFromSlice (1 : Fin ((21 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template228
      (Row074From000Witnesses[(indexAfter (n := 95) 74 (indexFromSlice (1 : Fin ((21 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row074From000[(indexAfter (n := 95) 74 (indexFromSlice (1 : Fin ((21 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row074From000Slice1Cell4 : Row074From000Claim (indexAfter (n := 95) 74 (indexFromSlice
    (1 : Fin ((21 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 74) (Row074From000Column (indexAfter
    (n := 95) 74 (indexFromSlice (1 : Fin ((21 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template228
      (Row074From000Witnesses[(indexAfter (n := 95) 74 (indexFromSlice (1 : Fin ((21 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row074From000[(indexAfter (n := 95) 74 (indexFromSlice (1 : Fin ((21 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row074From000Slice1 : ∀ j : Fin (indexSliceWidth 21 (1 : Fin ((21 + 15) / 16))),
    Row074From000Claim (indexAfter (n := 95) 74 (indexFromSlice (1 : Fin ((21 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row074From000Slice1Cell0
  · exact Row074From000Slice1Cell1
  · exact Row074From000Slice1Cell2
  · exact Row074From000Slice1Cell3
  · exact Row074From000Slice1Cell4

theorem Row074From000Tail : ∀ j : Fin 21, Row074From000Claim (indexAfter (n := 95) 74 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row074From000Slice0
  · exact Row074From000Slice1

theorem Row074From000Check : ∀ j : Fin 95, 74 ≤ j.val + 0 → Row074From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 74) Row074From000Tail j hupper


theorem Row074From000OK (j : Fin 95) (hupper : 74 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 74).val] = some F ∧
      decodeFlag root block.flags[(Row074From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row074From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row074From000Check j hupper)



/-- The pattern keys and flag relabelings for row 075 starting at column 000. -/
noncomputable def Row075From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11173 v13935;v1118\
    6 v13948;v11132 v13848;v11180 v13941;v12888 v13730;v12875 v13723;v12909 v13763;v12923 v13756;v\
    12882 v13669;v12916 v13749;v14789 v15077;v14834 v15027;v14828 v15070;v14846 v15096;v14795 v149\
    96;v14704 v14921;v14746 v14982;v02642;v02621;v02697"

/-- The serialization and relabeling witnesses for row 075 from column 000. -/
noncomputable def Row075From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11173/EN.Cert\
      ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove312 \
      v13935/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
      4.maskMove604;v11186/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
      kMoves.Part0002.maskMove312 v13948/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
      abe0806c6e.MaskMoves.Part0004.maskMove604;v11132/EN.Certificate.ReplayGluingRows.Block32\
      4.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove313 v13848/EN.Certificate.ReplayGlui\
      ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove605;v11180/EN.Certific\
      ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove313 v139\
      41/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.ma\
      skMove605;v12888/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
      es.Part0002.maskMove316 v13730/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
      806c6e.MaskMoves.Part0004.maskMove609;v12875/EN.Certificate.ReplayGluingRows.Block324.Sh\
      aredRowsc2abe0806c6e.MaskMoves.Part0002.maskMove316 v13723/EN.Certificate.ReplayGluingRo\
      ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove609;v12909/EN.Certificate.\
      ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove316 v13763/E\
      N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMo\
      ve609;v12923/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
      art0002.maskMove316 v13756/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
      6e.MaskMoves.Part0004.maskMove609;v12882/EN.Certificate.ReplayGluingRows.Block324.Shared\
      Rowsc2abe0806c6e.MaskMoves.Part0002.maskMove316 v13669/EN.Certificate.ReplayGluingRows.B\
      lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove609;v12916/EN.Certificate.Repl\
      ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove316 v13749/EN.Ce\
      rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove60\
      9;v14789/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
      002.maskMove319 v15077/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
      askMoves.Part0004.maskMove613;v14834/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
      c2abe0806c6e.MaskMoves.Part0002.maskMove320 v15027/EN.Certificate.ReplayGluingRows.Block\
      324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove613;v14828/EN.Certificate.ReplayGl\
      uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove319 v15070/EN.Certif\
      icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove613;v1\
      4846/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.\
      maskMove319 v15096/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
      oves.Part0004.maskMove613;v14795/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
      e0806c6e.MaskMoves.Part0002.maskMove320 v14996/EN.Certificate.ReplayGluingRows.Block324.\
      SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove612;v14704/EN.Certificate.ReplayGluing\
      Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove319 v14921/EN.Certificat\
      e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove613;v14746\
      /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.mask\
      Move320 v14982/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
      .Part0004.maskMove613;v02642/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
      6c6e.MaskMoves.Part0000.maskMove35;v02621/EN.Certificate.ReplayGluingRows.Block324.Share\
      dRowsc2abe0806c6e.MaskMoves.Part0000.maskMove35;v02697/EN.Certificate.ReplayGluingRows.B\
      lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove35"

/-- The block column at an offset from column 000 in row 075. -/
noncomputable def Row075From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 075 from column 000. -/
abbrev Row075From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 75) (Row075From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row075From000Witnesses[j.val]?.getD []) (Row075From000[j.val]?.getD ([], [])).1 = true

theorem Row075From000Slice0Cell0 : Row075From000Claim (indexAfter (n := 95) 75 (indexFromSlice
    (0 : Fin ((20 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 75) (Row075From000Column (indexAfter
    (n := 95) 75 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template225
      (Row075From000Witnesses[(indexAfter (n := 95) 75 (indexFromSlice (0 : Fin ((20 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row075From000[(indexAfter (n := 95) 75 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row075From000Slice0Cell1 : Row075From000Claim (indexAfter (n := 95) 75 (indexFromSlice
    (0 : Fin ((20 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 75) (Row075From000Column (indexAfter
    (n := 95) 75 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template225
      (Row075From000Witnesses[(indexAfter (n := 95) 75 (indexFromSlice (0 : Fin ((20 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row075From000[(indexAfter (n := 95) 75 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row075From000Slice0Cell2 : Row075From000Claim (indexAfter (n := 95) 75 (indexFromSlice
    (0 : Fin ((20 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 75) (Row075From000Column (indexAfter
    (n := 95) 75 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template225
      (Row075From000Witnesses[(indexAfter (n := 95) 75 (indexFromSlice (0 : Fin ((20 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row075From000[(indexAfter (n := 95) 75 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row075From000Slice0Cell3 : Row075From000Claim (indexAfter (n := 95) 75 (indexFromSlice
    (0 : Fin ((20 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 75) (Row075From000Column (indexAfter
    (n := 95) 75 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template225
      (Row075From000Witnesses[(indexAfter (n := 95) 75 (indexFromSlice (0 : Fin ((20 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row075From000[(indexAfter (n := 95) 75 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row075From000Slice0Cell4 : Row075From000Claim (indexAfter (n := 95) 75 (indexFromSlice
    (0 : Fin ((20 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 75) (Row075From000Column (indexAfter
    (n := 95) 75 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template226
      (Row075From000Witnesses[(indexAfter (n := 95) 75 (indexFromSlice (0 : Fin ((20 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row075From000[(indexAfter (n := 95) 75 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row075From000Slice0Cell5 : Row075From000Claim (indexAfter (n := 95) 75 (indexFromSlice
    (0 : Fin ((20 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 75) (Row075From000Column (indexAfter
    (n := 95) 75 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template226
      (Row075From000Witnesses[(indexAfter (n := 95) 75 (indexFromSlice (0 : Fin ((20 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row075From000[(indexAfter (n := 95) 75 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row075From000Slice0Cell6 : Row075From000Claim (indexAfter (n := 95) 75 (indexFromSlice
    (0 : Fin ((20 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 75) (Row075From000Column (indexAfter
    (n := 95) 75 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template226
      (Row075From000Witnesses[(indexAfter (n := 95) 75 (indexFromSlice (0 : Fin ((20 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row075From000[(indexAfter (n := 95) 75 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row075From000Slice0Cell7 : Row075From000Claim (indexAfter (n := 95) 75 (indexFromSlice
    (0 : Fin ((20 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 75) (Row075From000Column (indexAfter
    (n := 95) 75 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template226
      (Row075From000Witnesses[(indexAfter (n := 95) 75 (indexFromSlice (0 : Fin ((20 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row075From000[(indexAfter (n := 95) 75 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row075From000Slice0Cell8 : Row075From000Claim (indexAfter (n := 95) 75 (indexFromSlice
    (0 : Fin ((20 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 75) (Row075From000Column (indexAfter
    (n := 95) 75 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template226
      (Row075From000Witnesses[(indexAfter (n := 95) 75 (indexFromSlice (0 : Fin ((20 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row075From000[(indexAfter (n := 95) 75 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row075From000Slice0Cell9 : Row075From000Claim (indexAfter (n := 95) 75 (indexFromSlice
    (0 : Fin ((20 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 75) (Row075From000Column (indexAfter
    (n := 95) 75 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template226
      (Row075From000Witnesses[(indexAfter (n := 95) 75 (indexFromSlice (0 : Fin ((20 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row075From000[(indexAfter (n := 95) 75 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row075From000Slice0Cell10 : Row075From000Claim (indexAfter (n := 95) 75 (indexFromSlice
    (0 : Fin ((20 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 75) (Row075From000Column (indexAfter
    (n := 95) 75 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template227
      (Row075From000Witnesses[(indexAfter (n := 95) 75 (indexFromSlice (0 : Fin ((20 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row075From000[(indexAfter (n := 95) 75 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row075From000Slice0Cell11 : Row075From000Claim (indexAfter (n := 95) 75 (indexFromSlice
    (0 : Fin ((20 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 75) (Row075From000Column (indexAfter
    (n := 95) 75 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template227
      (Row075From000Witnesses[(indexAfter (n := 95) 75 (indexFromSlice (0 : Fin ((20 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row075From000[(indexAfter (n := 95) 75 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row075From000Slice0Cell12 : Row075From000Claim (indexAfter (n := 95) 75 (indexFromSlice
    (0 : Fin ((20 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 75) (Row075From000Column (indexAfter
    (n := 95) 75 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template227
      (Row075From000Witnesses[(indexAfter (n := 95) 75 (indexFromSlice (0 : Fin ((20 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row075From000[(indexAfter (n := 95) 75 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row075From000Slice0Cell13 : Row075From000Claim (indexAfter (n := 95) 75 (indexFromSlice
    (0 : Fin ((20 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 75) (Row075From000Column (indexAfter
    (n := 95) 75 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template227
      (Row075From000Witnesses[(indexAfter (n := 95) 75 (indexFromSlice (0 : Fin ((20 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row075From000[(indexAfter (n := 95) 75 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row075From000Slice0Cell14 : Row075From000Claim (indexAfter (n := 95) 75 (indexFromSlice
    (0 : Fin ((20 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 75) (Row075From000Column (indexAfter
    (n := 95) 75 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template227
      (Row075From000Witnesses[(indexAfter (n := 95) 75 (indexFromSlice (0 : Fin ((20 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row075From000[(indexAfter (n := 95) 75 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row075From000Slice0Cell15 : Row075From000Claim (indexAfter (n := 95) 75 (indexFromSlice
    (0 : Fin ((20 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 75) (Row075From000Column (indexAfter
    (n := 95) 75 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template227
      (Row075From000Witnesses[(indexAfter (n := 95) 75 (indexFromSlice (0 : Fin ((20 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row075From000[(indexAfter (n := 95) 75 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row075From000Slice0 : ∀ j : Fin (indexSliceWidth 20 (0 : Fin ((20 + 15) / 16))),
    Row075From000Claim (indexAfter (n := 95) 75 (indexFromSlice (0 : Fin ((20 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row075From000Slice0Cell0
  · exact Row075From000Slice0Cell1
  · exact Row075From000Slice0Cell2
  · exact Row075From000Slice0Cell3
  · exact Row075From000Slice0Cell4
  · exact Row075From000Slice0Cell5
  · exact Row075From000Slice0Cell6
  · exact Row075From000Slice0Cell7
  · exact Row075From000Slice0Cell8
  · exact Row075From000Slice0Cell9
  · exact Row075From000Slice0Cell10
  · exact Row075From000Slice0Cell11
  · exact Row075From000Slice0Cell12
  · exact Row075From000Slice0Cell13
  · exact Row075From000Slice0Cell14
  · exact Row075From000Slice0Cell15

theorem Row075From000Slice1Cell0 : Row075From000Claim (indexAfter (n := 95) 75 (indexFromSlice
    (1 : Fin ((20 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 75) (Row075From000Column (indexAfter
    (n := 95) 75 (indexFromSlice (1 : Fin ((20 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template227
      (Row075From000Witnesses[(indexAfter (n := 95) 75 (indexFromSlice (1 : Fin ((20 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row075From000[(indexAfter (n := 95) 75 (indexFromSlice (1 : Fin ((20 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row075From000Slice1Cell1 : Row075From000Claim (indexAfter (n := 95) 75 (indexFromSlice
    (1 : Fin ((20 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 75) (Row075From000Column (indexAfter
    (n := 95) 75 (indexFromSlice (1 : Fin ((20 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template228
      (Row075From000Witnesses[(indexAfter (n := 95) 75 (indexFromSlice (1 : Fin ((20 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row075From000[(indexAfter (n := 95) 75 (indexFromSlice (1 : Fin ((20 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row075From000Slice1Cell2 : Row075From000Claim (indexAfter (n := 95) 75 (indexFromSlice
    (1 : Fin ((20 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 75) (Row075From000Column (indexAfter
    (n := 95) 75 (indexFromSlice (1 : Fin ((20 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template228
      (Row075From000Witnesses[(indexAfter (n := 95) 75 (indexFromSlice (1 : Fin ((20 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row075From000[(indexAfter (n := 95) 75 (indexFromSlice (1 : Fin ((20 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row075From000Slice1Cell3 : Row075From000Claim (indexAfter (n := 95) 75 (indexFromSlice
    (1 : Fin ((20 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 75) (Row075From000Column (indexAfter
    (n := 95) 75 (indexFromSlice (1 : Fin ((20 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template228
      (Row075From000Witnesses[(indexAfter (n := 95) 75 (indexFromSlice (1 : Fin ((20 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row075From000[(indexAfter (n := 95) 75 (indexFromSlice (1 : Fin ((20 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row075From000Slice1 : ∀ j : Fin (indexSliceWidth 20 (1 : Fin ((20 + 15) / 16))),
    Row075From000Claim (indexAfter (n := 95) 75 (indexFromSlice (1 : Fin ((20 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row075From000Slice1Cell0
  · exact Row075From000Slice1Cell1
  · exact Row075From000Slice1Cell2
  · exact Row075From000Slice1Cell3

theorem Row075From000Tail : ∀ j : Fin 20, Row075From000Claim (indexAfter (n := 95) 75 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row075From000Slice0
  · exact Row075From000Slice1

theorem Row075From000Check : ∀ j : Fin 95, 75 ≤ j.val + 0 → Row075From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 75) Row075From000Tail j hupper


theorem Row075From000OK (j : Fin 95) (hupper : 75 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 75).val] = some F ∧
      decodeFlag root block.flags[(Row075From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row075From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row075From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block324.Rows072From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block324.Rows072From000

open EN.Certificate.ReplayGluingRows.Block324
    EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e



/-- The pattern keys and flag relabelings for row 076 starting at column 000. -/
noncomputable def Row076From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11233 v14008;v111\
    53 v13869;v11213 v13980;v12948 v13796;v12909 v13763;v13005 v13822;v13018 v13815;v12916 v13716;\
    v13012 v13815;v14814 v15115;v14852 v15041;v14846 v15096;v14871 v15122;v14820 v15010;v14715 v14\
    949;v14774 v15010;v02752;v02697;v02773"

/-- The serialization and relabeling witnesses for row 076 from column 000. -/
noncomputable def Row076From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11233/EN.Certific\
    ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove312 v14008/EN.\
    Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove604;v1\
    1153/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMo\
    ve313 v13869/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
    4.maskMove605;v11213/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
    .Part0002.maskMove313 v13980/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
    askMoves.Part0004.maskMove605;v12948/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0002.maskMove316 v13796/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
    wsc2abe0806c6e.MaskMoves.Part0004.maskMove609;v12909/EN.Certificate.ReplayGluingRows.Block324.\
    SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove316 v13763/EN.Certificate.ReplayGluingRows.B\
    lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove609;v13005/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove316 v13822/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove609;v13018/EN.Certif\
    icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove316 v13815/E\
    N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove608;\
    v12916/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.mask\
    Move317 v13716/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
    004.maskMove609;v13012/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
    es.Part0002.maskMove316 v13815/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
    .MaskMoves.Part0004.maskMove609;v14814/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
    e0806c6e.MaskMoves.Part0002.maskMove319 v15115/EN.Certificate.ReplayGluingRows.Block324.Shared\
    Rowsc2abe0806c6e.MaskMoves.Part0004.maskMove613;v14852/EN.Certificate.ReplayGluingRows.Block32\
    4.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove320 v15041/EN.Certificate.ReplayGluingRows\
    .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove613;v14846/EN.Certificate.ReplayGl\
    uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove319 v15096/EN.Certificate.\
    ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove613;v14871/EN.Cert\
    ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove319 v15122\
    /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove61\
    3;v14820/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.ma\
    skMove320 v15010/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0004.maskMove612;v14715/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0002.maskMove319 v14949/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0004.maskMove613;v14774/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0002.maskMove320 v15010/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0004.maskMove613;v02752/EN.Certificate.ReplayGluingRows.Block\
    324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove35;v02697/EN.Certificate.ReplayGluingRow\
    s.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove35;v02773/EN.Certificate.ReplayGl\
    uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove35"

/-- The block column at an offset from column 000 in row 076. -/
noncomputable def Row076From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 076 from column 000. -/
abbrev Row076From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 76) (Row076From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row076From000Witnesses[j.val]?.getD []) (Row076From000[j.val]?.getD ([], [])).1 = true

theorem Row076From000Slice0Cell0 : Row076From000Claim (indexAfter (n := 95) 76 (indexFromSlice
    (0 : Fin ((19 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 76) (Row076From000Column (indexAfter
    (n := 95) 76 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template225
      (Row076From000Witnesses[(indexAfter (n := 95) 76 (indexFromSlice (0 : Fin ((19 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row076From000[(indexAfter (n := 95) 76 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row076From000Slice0Cell1 : Row076From000Claim (indexAfter (n := 95) 76 (indexFromSlice
    (0 : Fin ((19 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 76) (Row076From000Column (indexAfter
    (n := 95) 76 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template225
      (Row076From000Witnesses[(indexAfter (n := 95) 76 (indexFromSlice (0 : Fin ((19 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row076From000[(indexAfter (n := 95) 76 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row076From000Slice0Cell2 : Row076From000Claim (indexAfter (n := 95) 76 (indexFromSlice
    (0 : Fin ((19 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 76) (Row076From000Column (indexAfter
    (n := 95) 76 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template225
      (Row076From000Witnesses[(indexAfter (n := 95) 76 (indexFromSlice (0 : Fin ((19 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row076From000[(indexAfter (n := 95) 76 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row076From000Slice0Cell3 : Row076From000Claim (indexAfter (n := 95) 76 (indexFromSlice
    (0 : Fin ((19 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 76) (Row076From000Column (indexAfter
    (n := 95) 76 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template226
      (Row076From000Witnesses[(indexAfter (n := 95) 76 (indexFromSlice (0 : Fin ((19 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row076From000[(indexAfter (n := 95) 76 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row076From000Slice0Cell4 : Row076From000Claim (indexAfter (n := 95) 76 (indexFromSlice
    (0 : Fin ((19 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 76) (Row076From000Column (indexAfter
    (n := 95) 76 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template226
      (Row076From000Witnesses[(indexAfter (n := 95) 76 (indexFromSlice (0 : Fin ((19 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row076From000[(indexAfter (n := 95) 76 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row076From000Slice0Cell5 : Row076From000Claim (indexAfter (n := 95) 76 (indexFromSlice
    (0 : Fin ((19 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 76) (Row076From000Column (indexAfter
    (n := 95) 76 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template226
      (Row076From000Witnesses[(indexAfter (n := 95) 76 (indexFromSlice (0 : Fin ((19 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row076From000[(indexAfter (n := 95) 76 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row076From000Slice0Cell6 : Row076From000Claim (indexAfter (n := 95) 76 (indexFromSlice
    (0 : Fin ((19 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 76) (Row076From000Column (indexAfter
    (n := 95) 76 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template226
      (Row076From000Witnesses[(indexAfter (n := 95) 76 (indexFromSlice (0 : Fin ((19 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row076From000[(indexAfter (n := 95) 76 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row076From000Slice0Cell7 : Row076From000Claim (indexAfter (n := 95) 76 (indexFromSlice
    (0 : Fin ((19 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 76) (Row076From000Column (indexAfter
    (n := 95) 76 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template226
      (Row076From000Witnesses[(indexAfter (n := 95) 76 (indexFromSlice (0 : Fin ((19 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row076From000[(indexAfter (n := 95) 76 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row076From000Slice0Cell8 : Row076From000Claim (indexAfter (n := 95) 76 (indexFromSlice
    (0 : Fin ((19 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 76) (Row076From000Column (indexAfter
    (n := 95) 76 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template226
      (Row076From000Witnesses[(indexAfter (n := 95) 76 (indexFromSlice (0 : Fin ((19 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row076From000[(indexAfter (n := 95) 76 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row076From000Slice0Cell9 : Row076From000Claim (indexAfter (n := 95) 76 (indexFromSlice
    (0 : Fin ((19 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 76) (Row076From000Column (indexAfter
    (n := 95) 76 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template227
      (Row076From000Witnesses[(indexAfter (n := 95) 76 (indexFromSlice (0 : Fin ((19 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row076From000[(indexAfter (n := 95) 76 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row076From000Slice0Cell10 : Row076From000Claim (indexAfter (n := 95) 76 (indexFromSlice
    (0 : Fin ((19 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 76) (Row076From000Column (indexAfter
    (n := 95) 76 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template227
      (Row076From000Witnesses[(indexAfter (n := 95) 76 (indexFromSlice (0 : Fin ((19 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row076From000[(indexAfter (n := 95) 76 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row076From000Slice0Cell11 : Row076From000Claim (indexAfter (n := 95) 76 (indexFromSlice
    (0 : Fin ((19 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 76) (Row076From000Column (indexAfter
    (n := 95) 76 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template227
      (Row076From000Witnesses[(indexAfter (n := 95) 76 (indexFromSlice (0 : Fin ((19 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row076From000[(indexAfter (n := 95) 76 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row076From000Slice0Cell12 : Row076From000Claim (indexAfter (n := 95) 76 (indexFromSlice
    (0 : Fin ((19 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 76) (Row076From000Column (indexAfter
    (n := 95) 76 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template227
      (Row076From000Witnesses[(indexAfter (n := 95) 76 (indexFromSlice (0 : Fin ((19 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row076From000[(indexAfter (n := 95) 76 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row076From000Slice0Cell13 : Row076From000Claim (indexAfter (n := 95) 76 (indexFromSlice
    (0 : Fin ((19 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 76) (Row076From000Column (indexAfter
    (n := 95) 76 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template227
      (Row076From000Witnesses[(indexAfter (n := 95) 76 (indexFromSlice (0 : Fin ((19 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row076From000[(indexAfter (n := 95) 76 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row076From000Slice0Cell14 : Row076From000Claim (indexAfter (n := 95) 76 (indexFromSlice
    (0 : Fin ((19 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 76) (Row076From000Column (indexAfter
    (n := 95) 76 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template227
      (Row076From000Witnesses[(indexAfter (n := 95) 76 (indexFromSlice (0 : Fin ((19 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row076From000[(indexAfter (n := 95) 76 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row076From000Slice0Cell15 : Row076From000Claim (indexAfter (n := 95) 76 (indexFromSlice
    (0 : Fin ((19 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 76) (Row076From000Column (indexAfter
    (n := 95) 76 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template227
      (Row076From000Witnesses[(indexAfter (n := 95) 76 (indexFromSlice (0 : Fin ((19 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row076From000[(indexAfter (n := 95) 76 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row076From000Slice0 : ∀ j : Fin (indexSliceWidth 19 (0 : Fin ((19 + 15) / 16))),
    Row076From000Claim (indexAfter (n := 95) 76 (indexFromSlice (0 : Fin ((19 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row076From000Slice0Cell0
  · exact Row076From000Slice0Cell1
  · exact Row076From000Slice0Cell2
  · exact Row076From000Slice0Cell3
  · exact Row076From000Slice0Cell4
  · exact Row076From000Slice0Cell5
  · exact Row076From000Slice0Cell6
  · exact Row076From000Slice0Cell7
  · exact Row076From000Slice0Cell8
  · exact Row076From000Slice0Cell9
  · exact Row076From000Slice0Cell10
  · exact Row076From000Slice0Cell11
  · exact Row076From000Slice0Cell12
  · exact Row076From000Slice0Cell13
  · exact Row076From000Slice0Cell14
  · exact Row076From000Slice0Cell15

theorem Row076From000Slice1Cell0 : Row076From000Claim (indexAfter (n := 95) 76 (indexFromSlice
    (1 : Fin ((19 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 76) (Row076From000Column (indexAfter
    (n := 95) 76 (indexFromSlice (1 : Fin ((19 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template228
      (Row076From000Witnesses[(indexAfter (n := 95) 76 (indexFromSlice (1 : Fin ((19 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row076From000[(indexAfter (n := 95) 76 (indexFromSlice (1 : Fin ((19 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row076From000Slice1Cell1 : Row076From000Claim (indexAfter (n := 95) 76 (indexFromSlice
    (1 : Fin ((19 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 76) (Row076From000Column (indexAfter
    (n := 95) 76 (indexFromSlice (1 : Fin ((19 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template228
      (Row076From000Witnesses[(indexAfter (n := 95) 76 (indexFromSlice (1 : Fin ((19 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row076From000[(indexAfter (n := 95) 76 (indexFromSlice (1 : Fin ((19 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row076From000Slice1Cell2 : Row076From000Claim (indexAfter (n := 95) 76 (indexFromSlice
    (1 : Fin ((19 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 76) (Row076From000Column (indexAfter
    (n := 95) 76 (indexFromSlice (1 : Fin ((19 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template228
      (Row076From000Witnesses[(indexAfter (n := 95) 76 (indexFromSlice (1 : Fin ((19 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row076From000[(indexAfter (n := 95) 76 (indexFromSlice (1 : Fin ((19 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row076From000Slice1 : ∀ j : Fin (indexSliceWidth 19 (1 : Fin ((19 + 15) / 16))),
    Row076From000Claim (indexAfter (n := 95) 76 (indexFromSlice (1 : Fin ((19 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row076From000Slice1Cell0
  · exact Row076From000Slice1Cell1
  · exact Row076From000Slice1Cell2

theorem Row076From000Tail : ∀ j : Fin 19, Row076From000Claim (indexAfter (n := 95) 76 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row076From000Slice0
  · exact Row076From000Slice1

theorem Row076From000Check : ∀ j : Fin 95, 76 ≤ j.val + 0 → Row076From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 76) Row076From000Tail j hupper


theorem Row076From000OK (j : Fin 95) (hupper : 76 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 76).val] = some F ∧
      decodeFlag root block.flags[(Row076From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row076From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row076From000Check j hupper)



/-- The pattern keys and flag relabelings for row 077 starting at column 000. -/
noncomputable def Row077From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11125 v1383\
      5;v11146 v13862;v12844 v13643;v12837 v13636;v12862 v13657;v12869 v13650;v12837 v13629;v1\
      2862 v13650;v14729 v15058;v14747 v15022;v14736 v15051;v14768 v15065;v14754 v14975;v1469\
      0 v14914;v14742 v14975;v02587;v02566;v02608"

/-- The serialization and relabeling witnesses for row 077 from column 000. -/
noncomputable def Row077From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11125/EN.Ce\
      rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove31\
      2 v13835/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
      004.maskMove604;v11146/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
      askMoves.Part0002.maskMove312 v13862/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
      c2abe0806c6e.MaskMoves.Part0004.maskMove604;v12844/EN.Certificate.ReplayGluingRows.Block\
      324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove316 v13643/EN.Certificate.ReplayGl\
      uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove609;v12837/EN.Certif\
      icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove316 v1\
      3636/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.\
      maskMove609;v12862/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
      oves.Part0002.maskMove316 v13657/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
      e0806c6e.MaskMoves.Part0004.maskMove609;v12869/EN.Certificate.ReplayGluingRows.Block324.\
      SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove316 v13650/EN.Certificate.ReplayGluing\
      Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove608;v12837/EN.Certificat\
      e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove317 v13629\
      /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.mask\
      Move609;v12862/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
      .Part0002.maskMove317 v13650/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
      6c6e.MaskMoves.Part0004.maskMove609;v14729/EN.Certificate.ReplayGluingRows.Block324.Shar\
      edRowsc2abe0806c6e.MaskMoves.Part0002.maskMove319 v15058/EN.Certificate.ReplayGluingRows\
      .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove613;v14747/EN.Certificate.Re\
      playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove319 v15022/EN.\
      Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove\
      613;v14736/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
      t0002.maskMove319 v15051/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
      .MaskMoves.Part0004.maskMove613;v14768/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
      wsc2abe0806c6e.MaskMoves.Part0002.maskMove319 v15065/EN.Certificate.ReplayGluingRows.Blo\
      ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove613;v14754/EN.Certificate.Replay\
      GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove319 v14975/EN.Cert\
      ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove612;\
      v14690/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
      2.maskMove319 v14914/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
      kMoves.Part0004.maskMove613;v14742/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
      abe0806c6e.MaskMoves.Part0002.maskMove320 v14975/EN.Certificate.ReplayGluingRows.Block32\
      4.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove613;v02587/EN.Certificate.ReplayGlui\
      ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove35;v02566/EN.Certifica\
      te.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove35;v02608\
      /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.mask\
      Move35"

/-- The block column at an offset from column 000 in row 077. -/
noncomputable def Row077From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 077 from column 000. -/
abbrev Row077From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 77) (Row077From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row077From000Witnesses[j.val]?.getD []) (Row077From000[j.val]?.getD ([], [])).1 = true

theorem Row077From000Slice0Cell0 : Row077From000Claim (indexAfter (n := 95) 77 (indexFromSlice
    (0 : Fin ((18 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 77) (Row077From000Column (indexAfter
    (n := 95) 77 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template225
      (Row077From000Witnesses[(indexAfter (n := 95) 77 (indexFromSlice (0 : Fin ((18 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row077From000[(indexAfter (n := 95) 77 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row077From000Slice0Cell1 : Row077From000Claim (indexAfter (n := 95) 77 (indexFromSlice
    (0 : Fin ((18 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 77) (Row077From000Column (indexAfter
    (n := 95) 77 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template225
      (Row077From000Witnesses[(indexAfter (n := 95) 77 (indexFromSlice (0 : Fin ((18 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row077From000[(indexAfter (n := 95) 77 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row077From000Slice0Cell2 : Row077From000Claim (indexAfter (n := 95) 77 (indexFromSlice
    (0 : Fin ((18 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 77) (Row077From000Column (indexAfter
    (n := 95) 77 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template226
      (Row077From000Witnesses[(indexAfter (n := 95) 77 (indexFromSlice (0 : Fin ((18 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row077From000[(indexAfter (n := 95) 77 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row077From000Slice0Cell3 : Row077From000Claim (indexAfter (n := 95) 77 (indexFromSlice
    (0 : Fin ((18 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 77) (Row077From000Column (indexAfter
    (n := 95) 77 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template226
      (Row077From000Witnesses[(indexAfter (n := 95) 77 (indexFromSlice (0 : Fin ((18 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row077From000[(indexAfter (n := 95) 77 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row077From000Slice0Cell4 : Row077From000Claim (indexAfter (n := 95) 77 (indexFromSlice
    (0 : Fin ((18 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 77) (Row077From000Column (indexAfter
    (n := 95) 77 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template226
      (Row077From000Witnesses[(indexAfter (n := 95) 77 (indexFromSlice (0 : Fin ((18 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row077From000[(indexAfter (n := 95) 77 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row077From000Slice0Cell5 : Row077From000Claim (indexAfter (n := 95) 77 (indexFromSlice
    (0 : Fin ((18 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 77) (Row077From000Column (indexAfter
    (n := 95) 77 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template226
      (Row077From000Witnesses[(indexAfter (n := 95) 77 (indexFromSlice (0 : Fin ((18 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row077From000[(indexAfter (n := 95) 77 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row077From000Slice0Cell6 : Row077From000Claim (indexAfter (n := 95) 77 (indexFromSlice
    (0 : Fin ((18 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 77) (Row077From000Column (indexAfter
    (n := 95) 77 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template226
      (Row077From000Witnesses[(indexAfter (n := 95) 77 (indexFromSlice (0 : Fin ((18 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row077From000[(indexAfter (n := 95) 77 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row077From000Slice0Cell7 : Row077From000Claim (indexAfter (n := 95) 77 (indexFromSlice
    (0 : Fin ((18 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 77) (Row077From000Column (indexAfter
    (n := 95) 77 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template226
      (Row077From000Witnesses[(indexAfter (n := 95) 77 (indexFromSlice (0 : Fin ((18 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row077From000[(indexAfter (n := 95) 77 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row077From000Slice0Cell8 : Row077From000Claim (indexAfter (n := 95) 77 (indexFromSlice
    (0 : Fin ((18 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 77) (Row077From000Column (indexAfter
    (n := 95) 77 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template227
      (Row077From000Witnesses[(indexAfter (n := 95) 77 (indexFromSlice (0 : Fin ((18 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row077From000[(indexAfter (n := 95) 77 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row077From000Slice0Cell9 : Row077From000Claim (indexAfter (n := 95) 77 (indexFromSlice
    (0 : Fin ((18 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 77) (Row077From000Column (indexAfter
    (n := 95) 77 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template227
      (Row077From000Witnesses[(indexAfter (n := 95) 77 (indexFromSlice (0 : Fin ((18 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row077From000[(indexAfter (n := 95) 77 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row077From000Slice0Cell10 : Row077From000Claim (indexAfter (n := 95) 77 (indexFromSlice
    (0 : Fin ((18 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 77) (Row077From000Column (indexAfter
    (n := 95) 77 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template227
      (Row077From000Witnesses[(indexAfter (n := 95) 77 (indexFromSlice (0 : Fin ((18 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row077From000[(indexAfter (n := 95) 77 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row077From000Slice0Cell11 : Row077From000Claim (indexAfter (n := 95) 77 (indexFromSlice
    (0 : Fin ((18 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 77) (Row077From000Column (indexAfter
    (n := 95) 77 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template227
      (Row077From000Witnesses[(indexAfter (n := 95) 77 (indexFromSlice (0 : Fin ((18 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row077From000[(indexAfter (n := 95) 77 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row077From000Slice0Cell12 : Row077From000Claim (indexAfter (n := 95) 77 (indexFromSlice
    (0 : Fin ((18 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 77) (Row077From000Column (indexAfter
    (n := 95) 77 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template227
      (Row077From000Witnesses[(indexAfter (n := 95) 77 (indexFromSlice (0 : Fin ((18 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row077From000[(indexAfter (n := 95) 77 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row077From000Slice0Cell13 : Row077From000Claim (indexAfter (n := 95) 77 (indexFromSlice
    (0 : Fin ((18 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 77) (Row077From000Column (indexAfter
    (n := 95) 77 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template227
      (Row077From000Witnesses[(indexAfter (n := 95) 77 (indexFromSlice (0 : Fin ((18 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row077From000[(indexAfter (n := 95) 77 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row077From000Slice0Cell14 : Row077From000Claim (indexAfter (n := 95) 77 (indexFromSlice
    (0 : Fin ((18 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 77) (Row077From000Column (indexAfter
    (n := 95) 77 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template227
      (Row077From000Witnesses[(indexAfter (n := 95) 77 (indexFromSlice (0 : Fin ((18 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row077From000[(indexAfter (n := 95) 77 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row077From000Slice0Cell15 : Row077From000Claim (indexAfter (n := 95) 77 (indexFromSlice
    (0 : Fin ((18 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 77) (Row077From000Column (indexAfter
    (n := 95) 77 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template228
      (Row077From000Witnesses[(indexAfter (n := 95) 77 (indexFromSlice (0 : Fin ((18 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row077From000[(indexAfter (n := 95) 77 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row077From000Slice0 : ∀ j : Fin (indexSliceWidth 18 (0 : Fin ((18 + 15) / 16))),
    Row077From000Claim (indexAfter (n := 95) 77 (indexFromSlice (0 : Fin ((18 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row077From000Slice0Cell0
  · exact Row077From000Slice0Cell1
  · exact Row077From000Slice0Cell2
  · exact Row077From000Slice0Cell3
  · exact Row077From000Slice0Cell4
  · exact Row077From000Slice0Cell5
  · exact Row077From000Slice0Cell6
  · exact Row077From000Slice0Cell7
  · exact Row077From000Slice0Cell8
  · exact Row077From000Slice0Cell9
  · exact Row077From000Slice0Cell10
  · exact Row077From000Slice0Cell11
  · exact Row077From000Slice0Cell12
  · exact Row077From000Slice0Cell13
  · exact Row077From000Slice0Cell14
  · exact Row077From000Slice0Cell15

theorem Row077From000Slice1Cell0 : Row077From000Claim (indexAfter (n := 95) 77 (indexFromSlice
    (1 : Fin ((18 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 77) (Row077From000Column (indexAfter
    (n := 95) 77 (indexFromSlice (1 : Fin ((18 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template228
      (Row077From000Witnesses[(indexAfter (n := 95) 77 (indexFromSlice (1 : Fin ((18 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row077From000[(indexAfter (n := 95) 77 (indexFromSlice (1 : Fin ((18 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row077From000Slice1Cell1 : Row077From000Claim (indexAfter (n := 95) 77 (indexFromSlice
    (1 : Fin ((18 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 77) (Row077From000Column (indexAfter
    (n := 95) 77 (indexFromSlice (1 : Fin ((18 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template228
      (Row077From000Witnesses[(indexAfter (n := 95) 77 (indexFromSlice (1 : Fin ((18 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row077From000[(indexAfter (n := 95) 77 (indexFromSlice (1 : Fin ((18 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row077From000Slice1 : ∀ j : Fin (indexSliceWidth 18 (1 : Fin ((18 + 15) / 16))),
    Row077From000Claim (indexAfter (n := 95) 77 (indexFromSlice (1 : Fin ((18 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row077From000Slice1Cell0
  · exact Row077From000Slice1Cell1

theorem Row077From000Tail : ∀ j : Fin 18, Row077From000Claim (indexAfter (n := 95) 77 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row077From000Slice0
  · exact Row077From000Slice1

theorem Row077From000Check : ∀ j : Fin 95, 77 ≤ j.val + 0 → Row077From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 77) Row077From000Tail j hupper


theorem Row077From000OK (j : Fin 95) (hupper : 77 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 77).val] = some F ∧
      decodeFlag root block.flags[(Row077From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row077From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row077From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block324.Rows072From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block324.Rows072From000

open EN.Certificate.ReplayGluingRows.Block324
    EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e



/-- The pattern keys and flag relabelings for row 078 starting at column 000. -/
noncomputable def Row078From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11206 v13974;v1\
    2936 v13742;v12895 v13737;v12973 v13763;v12980 v13749;v12895 v13688;v12973 v13756;v14807 v1508\
    9;v14838 v15027;v14839 v15084;v14864 v15096;v14806 v14982;v14710 v14935;v14760 v14996;v02676;v\
    02663;v02697"

/-- The serialization and relabeling witnesses for row 078 from column 000. -/
noncomputable def Row078From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11206/EN.Certif\
    icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove312 v13974/E\
    N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove604;\
    v12936/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.mask\
    Move316 v13742/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
    004.maskMove608;v12895/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
    es.Part0002.maskMove316 v13737/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
    .MaskMoves.Part0004.maskMove609;v12973/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
    e0806c6e.MaskMoves.Part0002.maskMove316 v13763/EN.Certificate.ReplayGluingRows.Block324.Shared\
    Rowsc2abe0806c6e.MaskMoves.Part0004.maskMove608;v12980/EN.Certificate.ReplayGluingRows.Block32\
    4.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove316 v13749/EN.Certificate.ReplayGluingRows\
    .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove608;v12895/EN.Certificate.ReplayGl\
    uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove317 v13688/EN.Certificate.\
    ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove609;v12973/EN.Cert\
    ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove317 v13756\
    /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove60\
    8;v14807/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.ma\
    skMove319 v15089/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0004.maskMove612;v14838/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0002.maskMove320 v15027/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0004.maskMove612;v14839/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0002.maskMove319 v15084/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0004.maskMove613;v14864/EN.Certificate.ReplayGluingRows.Block\
    324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove319 v15096/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove612;v14806/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove320 v14982/EN.Certificat\
    e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove612;v14710/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove320 v149\
    35/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove\
    613;v14760/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.\
    maskMove320 v14996/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0004.maskMove613;v02676/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
    kMoves.Part0000.maskMove34;v02663/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806\
    c6e.MaskMoves.Part0000.maskMove35;v02697/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0000.maskMove34"

/-- The block column at an offset from column 000 in row 078. -/
noncomputable def Row078From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 078 from column 000. -/
abbrev Row078From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 78) (Row078From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row078From000Witnesses[j.val]?.getD []) (Row078From000[j.val]?.getD ([], [])).1 = true

theorem Row078From000Slice0Cell0 : Row078From000Claim (indexAfter (n := 95) 78 (indexFromSlice
    (0 : Fin ((17 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 78) (Row078From000Column (indexAfter
    (n := 95) 78 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template225
      (Row078From000Witnesses[(indexAfter (n := 95) 78 (indexFromSlice (0 : Fin ((17 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row078From000[(indexAfter (n := 95) 78 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row078From000Slice0Cell1 : Row078From000Claim (indexAfter (n := 95) 78 (indexFromSlice
    (0 : Fin ((17 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 78) (Row078From000Column (indexAfter
    (n := 95) 78 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template226
      (Row078From000Witnesses[(indexAfter (n := 95) 78 (indexFromSlice (0 : Fin ((17 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row078From000[(indexAfter (n := 95) 78 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row078From000Slice0Cell2 : Row078From000Claim (indexAfter (n := 95) 78 (indexFromSlice
    (0 : Fin ((17 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 78) (Row078From000Column (indexAfter
    (n := 95) 78 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template226
      (Row078From000Witnesses[(indexAfter (n := 95) 78 (indexFromSlice (0 : Fin ((17 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row078From000[(indexAfter (n := 95) 78 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row078From000Slice0Cell3 : Row078From000Claim (indexAfter (n := 95) 78 (indexFromSlice
    (0 : Fin ((17 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 78) (Row078From000Column (indexAfter
    (n := 95) 78 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template226
      (Row078From000Witnesses[(indexAfter (n := 95) 78 (indexFromSlice (0 : Fin ((17 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row078From000[(indexAfter (n := 95) 78 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row078From000Slice0Cell4 : Row078From000Claim (indexAfter (n := 95) 78 (indexFromSlice
    (0 : Fin ((17 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 78) (Row078From000Column (indexAfter
    (n := 95) 78 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template226
      (Row078From000Witnesses[(indexAfter (n := 95) 78 (indexFromSlice (0 : Fin ((17 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row078From000[(indexAfter (n := 95) 78 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row078From000Slice0Cell5 : Row078From000Claim (indexAfter (n := 95) 78 (indexFromSlice
    (0 : Fin ((17 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 78) (Row078From000Column (indexAfter
    (n := 95) 78 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template226
      (Row078From000Witnesses[(indexAfter (n := 95) 78 (indexFromSlice (0 : Fin ((17 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row078From000[(indexAfter (n := 95) 78 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row078From000Slice0Cell6 : Row078From000Claim (indexAfter (n := 95) 78 (indexFromSlice
    (0 : Fin ((17 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 78) (Row078From000Column (indexAfter
    (n := 95) 78 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template226
      (Row078From000Witnesses[(indexAfter (n := 95) 78 (indexFromSlice (0 : Fin ((17 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row078From000[(indexAfter (n := 95) 78 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row078From000Slice0Cell7 : Row078From000Claim (indexAfter (n := 95) 78 (indexFromSlice
    (0 : Fin ((17 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 78) (Row078From000Column (indexAfter
    (n := 95) 78 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template227
      (Row078From000Witnesses[(indexAfter (n := 95) 78 (indexFromSlice (0 : Fin ((17 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row078From000[(indexAfter (n := 95) 78 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row078From000Slice0Cell8 : Row078From000Claim (indexAfter (n := 95) 78 (indexFromSlice
    (0 : Fin ((17 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 78) (Row078From000Column (indexAfter
    (n := 95) 78 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template227
      (Row078From000Witnesses[(indexAfter (n := 95) 78 (indexFromSlice (0 : Fin ((17 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row078From000[(indexAfter (n := 95) 78 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row078From000Slice0Cell9 : Row078From000Claim (indexAfter (n := 95) 78 (indexFromSlice
    (0 : Fin ((17 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 78) (Row078From000Column (indexAfter
    (n := 95) 78 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template227
      (Row078From000Witnesses[(indexAfter (n := 95) 78 (indexFromSlice (0 : Fin ((17 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row078From000[(indexAfter (n := 95) 78 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row078From000Slice0Cell10 : Row078From000Claim (indexAfter (n := 95) 78 (indexFromSlice
    (0 : Fin ((17 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 78) (Row078From000Column (indexAfter
    (n := 95) 78 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template227
      (Row078From000Witnesses[(indexAfter (n := 95) 78 (indexFromSlice (0 : Fin ((17 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row078From000[(indexAfter (n := 95) 78 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row078From000Slice0Cell11 : Row078From000Claim (indexAfter (n := 95) 78 (indexFromSlice
    (0 : Fin ((17 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 78) (Row078From000Column (indexAfter
    (n := 95) 78 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template227
      (Row078From000Witnesses[(indexAfter (n := 95) 78 (indexFromSlice (0 : Fin ((17 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row078From000[(indexAfter (n := 95) 78 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row078From000Slice0Cell12 : Row078From000Claim (indexAfter (n := 95) 78 (indexFromSlice
    (0 : Fin ((17 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 78) (Row078From000Column (indexAfter
    (n := 95) 78 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template227
      (Row078From000Witnesses[(indexAfter (n := 95) 78 (indexFromSlice (0 : Fin ((17 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row078From000[(indexAfter (n := 95) 78 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row078From000Slice0Cell13 : Row078From000Claim (indexAfter (n := 95) 78 (indexFromSlice
    (0 : Fin ((17 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 78) (Row078From000Column (indexAfter
    (n := 95) 78 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template227
      (Row078From000Witnesses[(indexAfter (n := 95) 78 (indexFromSlice (0 : Fin ((17 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row078From000[(indexAfter (n := 95) 78 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row078From000Slice0Cell14 : Row078From000Claim (indexAfter (n := 95) 78 (indexFromSlice
    (0 : Fin ((17 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 78) (Row078From000Column (indexAfter
    (n := 95) 78 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template228
      (Row078From000Witnesses[(indexAfter (n := 95) 78 (indexFromSlice (0 : Fin ((17 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row078From000[(indexAfter (n := 95) 78 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row078From000Slice0Cell15 : Row078From000Claim (indexAfter (n := 95) 78 (indexFromSlice
    (0 : Fin ((17 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 78) (Row078From000Column (indexAfter
    (n := 95) 78 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template228
      (Row078From000Witnesses[(indexAfter (n := 95) 78 (indexFromSlice (0 : Fin ((17 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row078From000[(indexAfter (n := 95) 78 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row078From000Slice0 : ∀ j : Fin (indexSliceWidth 17 (0 : Fin ((17 + 15) / 16))),
    Row078From000Claim (indexAfter (n := 95) 78 (indexFromSlice (0 : Fin ((17 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row078From000Slice0Cell0
  · exact Row078From000Slice0Cell1
  · exact Row078From000Slice0Cell2
  · exact Row078From000Slice0Cell3
  · exact Row078From000Slice0Cell4
  · exact Row078From000Slice0Cell5
  · exact Row078From000Slice0Cell6
  · exact Row078From000Slice0Cell7
  · exact Row078From000Slice0Cell8
  · exact Row078From000Slice0Cell9
  · exact Row078From000Slice0Cell10
  · exact Row078From000Slice0Cell11
  · exact Row078From000Slice0Cell12
  · exact Row078From000Slice0Cell13
  · exact Row078From000Slice0Cell14
  · exact Row078From000Slice0Cell15

theorem Row078From000Slice1Cell0 : Row078From000Claim (indexAfter (n := 95) 78 (indexFromSlice
    (1 : Fin ((17 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 78) (Row078From000Column (indexAfter
    (n := 95) 78 (indexFromSlice (1 : Fin ((17 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template228
      (Row078From000Witnesses[(indexAfter (n := 95) 78 (indexFromSlice (1 : Fin ((17 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row078From000[(indexAfter (n := 95) 78 (indexFromSlice (1 : Fin ((17 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row078From000Slice1 : ∀ j : Fin (indexSliceWidth 17 (1 : Fin ((17 + 15) / 16))),
    Row078From000Claim (indexAfter (n := 95) 78 (indexFromSlice (1 : Fin ((17 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row078From000Slice1Cell0

theorem Row078From000Tail : ∀ j : Fin 17, Row078From000Claim (indexAfter (n := 95) 78 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row078From000Slice0
  · exact Row078From000Slice1

theorem Row078From000Check : ∀ j : Fin 95, 78 ≤ j.val + 0 → Row078From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 78) Row078From000Tail j hupper


theorem Row078From000OK (j : Fin 95) (hupper : 78 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 78).val] = some F ∧
      decodeFlag root block.flags[(Row078From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row078From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row078From000Check j hupper)



/-- The pattern keys and flag relabelings for row 079 starting at column 000. -/
noncomputable def Row079From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v09273 v12182;v\
    09192 v12150;v09279 v12193;v09285 v12187;v09231 v12150;v09292 v12193;v13770 v14283;v13777 v142\
    23;v13676 v14255;v13782 v14295;v13695 v14144;v13643 v14084;v13742 v14191;v02150;v02066;v02182"

/-- The serialization and relabeling witnesses for row 079 from column 000. -/
noncomputable def Row079From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v09273/EN.\
      Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove\
      321 v12182/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
      t0004.maskMove614;v09192/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
      .MaskMoves.Part0002.maskMove321 v12150/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
      wsc2abe0806c6e.MaskMoves.Part0004.maskMove614;v09279/EN.Certificate.ReplayGluingRows.Blo\
      ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove321 v12193/EN.Certificate.Replay\
      GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove614;v09285/EN.Cert\
      ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove322 \
      v12187/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
      4.maskMove615;v09231/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
      kMoves.Part0002.maskMove322 v12150/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
      abe0806c6e.MaskMoves.Part0004.maskMove616;v09292/EN.Certificate.ReplayGluingRows.Block32\
      4.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove322 v12193/EN.Certificate.ReplayGlui\
      ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove616;v13770/EN.Certific\
      ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove323 v142\
      83/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.ma\
      skMove619;v13777/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
      es.Part0002.maskMove323 v14223/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
      806c6e.MaskMoves.Part0004.maskMove619;v13676/EN.Certificate.ReplayGluingRows.Block324.Sh\
      aredRowsc2abe0806c6e.MaskMoves.Part0002.maskMove323 v14255/EN.Certificate.ReplayGluingRo\
      ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove619;v13782/EN.Certificate.\
      ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove323 v14295/E\
      N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMo\
      ve619;v13695/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
      art0002.maskMove324 v14144/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
      6e.MaskMoves.Part0004.maskMove619;v13643/EN.Certificate.ReplayGluingRows.Block324.Shared\
      Rowsc2abe0806c6e.MaskMoves.Part0002.maskMove323 v14084/EN.Certificate.ReplayGluingRows.B\
      lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove619;v13742/EN.Certificate.Repl\
      ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove324 v14191/EN.Ce\
      rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove61\
      9;v02150/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
      000.maskMove36;v02066/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Ma\
      skMoves.Part0000.maskMove36;v02182/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
      abe0806c6e.MaskMoves.Part0000.maskMove36"

/-- The block column at an offset from column 000 in row 079. -/
noncomputable def Row079From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 079 from column 000. -/
abbrev Row079From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 79) (Row079From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row079From000Witnesses[j.val]?.getD []) (Row079From000[j.val]?.getD ([], [])).1 = true

theorem Row079From000Slice0Cell0 : Row079From000Claim (indexAfter (n := 95) 79 (indexFromSlice
    (0 : Fin ((16 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 79) (Row079From000Column (indexAfter
    (n := 95) 79 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template229
      (Row079From000Witnesses[(indexAfter (n := 95) 79 (indexFromSlice (0 : Fin ((16 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row079From000[(indexAfter (n := 95) 79 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row079From000Slice0Cell1 : Row079From000Claim (indexAfter (n := 95) 79 (indexFromSlice
    (0 : Fin ((16 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 79) (Row079From000Column (indexAfter
    (n := 95) 79 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template229
      (Row079From000Witnesses[(indexAfter (n := 95) 79 (indexFromSlice (0 : Fin ((16 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row079From000[(indexAfter (n := 95) 79 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row079From000Slice0Cell2 : Row079From000Claim (indexAfter (n := 95) 79 (indexFromSlice
    (0 : Fin ((16 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 79) (Row079From000Column (indexAfter
    (n := 95) 79 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template229
      (Row079From000Witnesses[(indexAfter (n := 95) 79 (indexFromSlice (0 : Fin ((16 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row079From000[(indexAfter (n := 95) 79 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row079From000Slice0Cell3 : Row079From000Claim (indexAfter (n := 95) 79 (indexFromSlice
    (0 : Fin ((16 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 79) (Row079From000Column (indexAfter
    (n := 95) 79 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template229
      (Row079From000Witnesses[(indexAfter (n := 95) 79 (indexFromSlice (0 : Fin ((16 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row079From000[(indexAfter (n := 95) 79 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row079From000Slice0Cell4 : Row079From000Claim (indexAfter (n := 95) 79 (indexFromSlice
    (0 : Fin ((16 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 79) (Row079From000Column (indexAfter
    (n := 95) 79 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template229
      (Row079From000Witnesses[(indexAfter (n := 95) 79 (indexFromSlice (0 : Fin ((16 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row079From000[(indexAfter (n := 95) 79 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row079From000Slice0Cell5 : Row079From000Claim (indexAfter (n := 95) 79 (indexFromSlice
    (0 : Fin ((16 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 79) (Row079From000Column (indexAfter
    (n := 95) 79 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template229
      (Row079From000Witnesses[(indexAfter (n := 95) 79 (indexFromSlice (0 : Fin ((16 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row079From000[(indexAfter (n := 95) 79 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row079From000Slice0Cell6 : Row079From000Claim (indexAfter (n := 95) 79 (indexFromSlice
    (0 : Fin ((16 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 79) (Row079From000Column (indexAfter
    (n := 95) 79 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template230
      (Row079From000Witnesses[(indexAfter (n := 95) 79 (indexFromSlice (0 : Fin ((16 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row079From000[(indexAfter (n := 95) 79 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row079From000Slice0Cell7 : Row079From000Claim (indexAfter (n := 95) 79 (indexFromSlice
    (0 : Fin ((16 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 79) (Row079From000Column (indexAfter
    (n := 95) 79 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template230
      (Row079From000Witnesses[(indexAfter (n := 95) 79 (indexFromSlice (0 : Fin ((16 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row079From000[(indexAfter (n := 95) 79 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row079From000Slice0Cell8 : Row079From000Claim (indexAfter (n := 95) 79 (indexFromSlice
    (0 : Fin ((16 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 79) (Row079From000Column (indexAfter
    (n := 95) 79 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template230
      (Row079From000Witnesses[(indexAfter (n := 95) 79 (indexFromSlice (0 : Fin ((16 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row079From000[(indexAfter (n := 95) 79 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row079From000Slice0Cell9 : Row079From000Claim (indexAfter (n := 95) 79 (indexFromSlice
    (0 : Fin ((16 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 79) (Row079From000Column (indexAfter
    (n := 95) 79 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template230
      (Row079From000Witnesses[(indexAfter (n := 95) 79 (indexFromSlice (0 : Fin ((16 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row079From000[(indexAfter (n := 95) 79 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row079From000Slice0Cell10 : Row079From000Claim (indexAfter (n := 95) 79 (indexFromSlice
    (0 : Fin ((16 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 79) (Row079From000Column (indexAfter
    (n := 95) 79 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template230
      (Row079From000Witnesses[(indexAfter (n := 95) 79 (indexFromSlice (0 : Fin ((16 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row079From000[(indexAfter (n := 95) 79 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row079From000Slice0Cell11 : Row079From000Claim (indexAfter (n := 95) 79 (indexFromSlice
    (0 : Fin ((16 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 79) (Row079From000Column (indexAfter
    (n := 95) 79 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template230
      (Row079From000Witnesses[(indexAfter (n := 95) 79 (indexFromSlice (0 : Fin ((16 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row079From000[(indexAfter (n := 95) 79 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row079From000Slice0Cell12 : Row079From000Claim (indexAfter (n := 95) 79 (indexFromSlice
    (0 : Fin ((16 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 79) (Row079From000Column (indexAfter
    (n := 95) 79 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template230
      (Row079From000Witnesses[(indexAfter (n := 95) 79 (indexFromSlice (0 : Fin ((16 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row079From000[(indexAfter (n := 95) 79 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row079From000Slice0Cell13 : Row079From000Claim (indexAfter (n := 95) 79 (indexFromSlice
    (0 : Fin ((16 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 79) (Row079From000Column (indexAfter
    (n := 95) 79 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template231
      (Row079From000Witnesses[(indexAfter (n := 95) 79 (indexFromSlice (0 : Fin ((16 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row079From000[(indexAfter (n := 95) 79 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row079From000Slice0Cell14 : Row079From000Claim (indexAfter (n := 95) 79 (indexFromSlice
    (0 : Fin ((16 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 79) (Row079From000Column (indexAfter
    (n := 95) 79 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template231
      (Row079From000Witnesses[(indexAfter (n := 95) 79 (indexFromSlice (0 : Fin ((16 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row079From000[(indexAfter (n := 95) 79 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row079From000Slice0Cell15 : Row079From000Claim (indexAfter (n := 95) 79 (indexFromSlice
    (0 : Fin ((16 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 79) (Row079From000Column (indexAfter
    (n := 95) 79 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template231
      (Row079From000Witnesses[(indexAfter (n := 95) 79 (indexFromSlice (0 : Fin ((16 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row079From000[(indexAfter (n := 95) 79 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row079From000Slice0 : ∀ j : Fin (indexSliceWidth 16 (0 : Fin ((16 + 15) / 16))),
    Row079From000Claim (indexAfter (n := 95) 79 (indexFromSlice (0 : Fin ((16 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row079From000Slice0Cell0
  · exact Row079From000Slice0Cell1
  · exact Row079From000Slice0Cell2
  · exact Row079From000Slice0Cell3
  · exact Row079From000Slice0Cell4
  · exact Row079From000Slice0Cell5
  · exact Row079From000Slice0Cell6
  · exact Row079From000Slice0Cell7
  · exact Row079From000Slice0Cell8
  · exact Row079From000Slice0Cell9
  · exact Row079From000Slice0Cell10
  · exact Row079From000Slice0Cell11
  · exact Row079From000Slice0Cell12
  · exact Row079From000Slice0Cell13
  · exact Row079From000Slice0Cell14
  · exact Row079From000Slice0Cell15

theorem Row079From000Tail : ∀ j : Fin 16, Row079From000Claim (indexAfter (n := 95) 79 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row079From000Slice0

theorem Row079From000Check : ∀ j : Fin 95, 79 ≤ j.val + 0 → Row079From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 79) Row079From000Tail j hupper


theorem Row079From000OK (j : Fin 95) (hupper : 79 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 79).val] = some F ∧
      decodeFlag root block.flags[(Row079From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row079From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row079From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block324.Rows072From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block324.Rows080From000

open EN.Certificate.ReplayGluingRows.Block324
    EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e



/-- The pattern keys and flag relabelings for row 080 starting at column 000. -/
noncomputable def Row080From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v09179 v12138;\
    v09198 v12163;v09204 v12156;v09185 v12144;v09211 v12175;v13676 v14255;v13695 v14216;v13662 v14\
    242;v13702 v14269;v13683 v14130;v13629 v14077;v13688 v14184;v02066;v02029;v02108"

/-- The serialization and relabeling witnesses for row 080 from column 000. -/
noncomputable def Row080From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v09179/EN.Cert\
    ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove321 v12138\
    /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove61\
    4;v09198/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.ma\
    skMove321 v12163/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0004.maskMove614;v09204/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0002.maskMove322 v12156/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0004.maskMove615;v09185/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0002.maskMove322 v12144/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0004.maskMove615;v09211/EN.Certificate.ReplayGluingRows.Block\
    324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove322 v12175/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove615;v13676/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove323 v14255/EN.Certificat\
    e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove619;v13695/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove323 v142\
    16/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove\
    619;v13662/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.\
    maskMove323 v14242/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0004.maskMove619;v13702/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
    kMoves.Part0002.maskMove323 v14269/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
    6c6e.MaskMoves.Part0004.maskMove619;v13683/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
    c2abe0806c6e.MaskMoves.Part0002.maskMove323 v14130/EN.Certificate.ReplayGluingRows.Block324.Sh\
    aredRowsc2abe0806c6e.MaskMoves.Part0004.maskMove619;v13629/EN.Certificate.ReplayGluingRows.Blo\
    ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove323 v14077/EN.Certificate.ReplayGluing\
    Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove619;v13688/EN.Certificate.Repl\
    ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove323 v14184/EN.Certific\
    ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove619;v02066/EN.\
    Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove36;v02\
    029/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMov\
    e36;v02108/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.\
    maskMove36"

/-- The block column at an offset from column 000 in row 080. -/
noncomputable def Row080From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 080 from column 000. -/
abbrev Row080From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 80) (Row080From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row080From000Witnesses[j.val]?.getD []) (Row080From000[j.val]?.getD ([], [])).1 = true

theorem Row080From000Slice0Cell0 : Row080From000Claim (indexAfter (n := 95) 80 (indexFromSlice
    (0 : Fin ((15 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 80) (Row080From000Column (indexAfter
    (n := 95) 80 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template229
      (Row080From000Witnesses[(indexAfter (n := 95) 80 (indexFromSlice (0 : Fin ((15 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row080From000[(indexAfter (n := 95) 80 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row080From000Slice0Cell1 : Row080From000Claim (indexAfter (n := 95) 80 (indexFromSlice
    (0 : Fin ((15 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 80) (Row080From000Column (indexAfter
    (n := 95) 80 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template229
      (Row080From000Witnesses[(indexAfter (n := 95) 80 (indexFromSlice (0 : Fin ((15 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row080From000[(indexAfter (n := 95) 80 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row080From000Slice0Cell2 : Row080From000Claim (indexAfter (n := 95) 80 (indexFromSlice
    (0 : Fin ((15 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 80) (Row080From000Column (indexAfter
    (n := 95) 80 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template229
      (Row080From000Witnesses[(indexAfter (n := 95) 80 (indexFromSlice (0 : Fin ((15 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row080From000[(indexAfter (n := 95) 80 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row080From000Slice0Cell3 : Row080From000Claim (indexAfter (n := 95) 80 (indexFromSlice
    (0 : Fin ((15 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 80) (Row080From000Column (indexAfter
    (n := 95) 80 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template229
      (Row080From000Witnesses[(indexAfter (n := 95) 80 (indexFromSlice (0 : Fin ((15 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row080From000[(indexAfter (n := 95) 80 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row080From000Slice0Cell4 : Row080From000Claim (indexAfter (n := 95) 80 (indexFromSlice
    (0 : Fin ((15 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 80) (Row080From000Column (indexAfter
    (n := 95) 80 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template229
      (Row080From000Witnesses[(indexAfter (n := 95) 80 (indexFromSlice (0 : Fin ((15 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row080From000[(indexAfter (n := 95) 80 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row080From000Slice0Cell5 : Row080From000Claim (indexAfter (n := 95) 80 (indexFromSlice
    (0 : Fin ((15 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 80) (Row080From000Column (indexAfter
    (n := 95) 80 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template230
      (Row080From000Witnesses[(indexAfter (n := 95) 80 (indexFromSlice (0 : Fin ((15 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row080From000[(indexAfter (n := 95) 80 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row080From000Slice0Cell6 : Row080From000Claim (indexAfter (n := 95) 80 (indexFromSlice
    (0 : Fin ((15 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 80) (Row080From000Column (indexAfter
    (n := 95) 80 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template230
      (Row080From000Witnesses[(indexAfter (n := 95) 80 (indexFromSlice (0 : Fin ((15 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row080From000[(indexAfter (n := 95) 80 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row080From000Slice0Cell7 : Row080From000Claim (indexAfter (n := 95) 80 (indexFromSlice
    (0 : Fin ((15 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 80) (Row080From000Column (indexAfter
    (n := 95) 80 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template230
      (Row080From000Witnesses[(indexAfter (n := 95) 80 (indexFromSlice (0 : Fin ((15 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row080From000[(indexAfter (n := 95) 80 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row080From000Slice0Cell8 : Row080From000Claim (indexAfter (n := 95) 80 (indexFromSlice
    (0 : Fin ((15 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 80) (Row080From000Column (indexAfter
    (n := 95) 80 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template230
      (Row080From000Witnesses[(indexAfter (n := 95) 80 (indexFromSlice (0 : Fin ((15 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row080From000[(indexAfter (n := 95) 80 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row080From000Slice0Cell9 : Row080From000Claim (indexAfter (n := 95) 80 (indexFromSlice
    (0 : Fin ((15 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 80) (Row080From000Column (indexAfter
    (n := 95) 80 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template230
      (Row080From000Witnesses[(indexAfter (n := 95) 80 (indexFromSlice (0 : Fin ((15 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row080From000[(indexAfter (n := 95) 80 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row080From000Slice0Cell10 : Row080From000Claim (indexAfter (n := 95) 80 (indexFromSlice
    (0 : Fin ((15 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 80) (Row080From000Column (indexAfter
    (n := 95) 80 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template230
      (Row080From000Witnesses[(indexAfter (n := 95) 80 (indexFromSlice (0 : Fin ((15 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row080From000[(indexAfter (n := 95) 80 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row080From000Slice0Cell11 : Row080From000Claim (indexAfter (n := 95) 80 (indexFromSlice
    (0 : Fin ((15 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 80) (Row080From000Column (indexAfter
    (n := 95) 80 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template230
      (Row080From000Witnesses[(indexAfter (n := 95) 80 (indexFromSlice (0 : Fin ((15 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row080From000[(indexAfter (n := 95) 80 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row080From000Slice0Cell12 : Row080From000Claim (indexAfter (n := 95) 80 (indexFromSlice
    (0 : Fin ((15 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 80) (Row080From000Column (indexAfter
    (n := 95) 80 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template231
      (Row080From000Witnesses[(indexAfter (n := 95) 80 (indexFromSlice (0 : Fin ((15 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row080From000[(indexAfter (n := 95) 80 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row080From000Slice0Cell13 : Row080From000Claim (indexAfter (n := 95) 80 (indexFromSlice
    (0 : Fin ((15 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 80) (Row080From000Column (indexAfter
    (n := 95) 80 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template231
      (Row080From000Witnesses[(indexAfter (n := 95) 80 (indexFromSlice (0 : Fin ((15 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row080From000[(indexAfter (n := 95) 80 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row080From000Slice0Cell14 : Row080From000Claim (indexAfter (n := 95) 80 (indexFromSlice
    (0 : Fin ((15 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 80) (Row080From000Column (indexAfter
    (n := 95) 80 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template231
      (Row080From000Witnesses[(indexAfter (n := 95) 80 (indexFromSlice (0 : Fin ((15 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row080From000[(indexAfter (n := 95) 80 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row080From000Slice0 : ∀ j : Fin (indexSliceWidth 15 (0 : Fin ((15 + 15) / 16))),
    Row080From000Claim (indexAfter (n := 95) 80 (indexFromSlice (0 : Fin ((15 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row080From000Slice0Cell0
  · exact Row080From000Slice0Cell1
  · exact Row080From000Slice0Cell2
  · exact Row080From000Slice0Cell3
  · exact Row080From000Slice0Cell4
  · exact Row080From000Slice0Cell5
  · exact Row080From000Slice0Cell6
  · exact Row080From000Slice0Cell7
  · exact Row080From000Slice0Cell8
  · exact Row080From000Slice0Cell9
  · exact Row080From000Slice0Cell10
  · exact Row080From000Slice0Cell11
  · exact Row080From000Slice0Cell12
  · exact Row080From000Slice0Cell13
  · exact Row080From000Slice0Cell14

theorem Row080From000Tail : ∀ j : Fin 15, Row080From000Claim (indexAfter (n := 95) 80 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row080From000Slice0

theorem Row080From000Check : ∀ j : Fin 95, 80 ≤ j.val + 0 → Row080From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 80) Row080From000Tail j hupper


theorem Row080From000OK (j : Fin 95) (hupper : 80 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 80).val] = some F ∧
      decodeFlag root block.flags[(Row080From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row080From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row080From000Check j hupper)



/-- The pattern keys and flag relabelings for row 081 starting at column 000. -/
noncomputable def Row081From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v09299 v\
      12224;v09305 v12211;v09238 v12175;v09312 v12230;v13782 v14295;v13789 v14235;v13702 v1426\
      9;v13803 v14315;v13709 v14158;v13650 v14096;v13756 v14203;v02182;v02108;v02240"

/-- The serialization and relabeling witnesses for row 081 from column 000. -/
noncomputable def Row081From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v09299/EN.Cer\
    tificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove321 v1222\
    4/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove6\
    14;v09305/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.m\
    askMove322 v12211/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Pa\
    rt0004.maskMove615;v09238/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mask\
    Moves.Part0002.maskMove322 v12175/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806\
    c6e.MaskMoves.Part0004.maskMove616;v09312/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc\
    2abe0806c6e.MaskMoves.Part0002.maskMove322 v12230/EN.Certificate.ReplayGluingRows.Block324.Sha\
    redRowsc2abe0806c6e.MaskMoves.Part0004.maskMove615;v13782/EN.Certificate.ReplayGluingRows.Bloc\
    k324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove323 v14295/EN.Certificate.ReplayGluingR\
    ows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove619;v13789/EN.Certificate.Repla\
    yGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove324 v14235/EN.Certifica\
    te.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove619;v13702/EN.C\
    ertificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove323 v14\
    269/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMov\
    e619;v13803/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002\
    .maskMove323 v14315/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.\
    Part0004.maskMove619;v13709/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Ma\
    skMoves.Part0002.maskMove324 v14158/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe08\
    06c6e.MaskMoves.Part0004.maskMove619;v13650/EN.Certificate.ReplayGluingRows.Block324.SharedRow\
    sc2abe0806c6e.MaskMoves.Part0002.maskMove323 v14096/EN.Certificate.ReplayGluingRows.Block324.S\
    haredRowsc2abe0806c6e.MaskMoves.Part0004.maskMove619;v13756/EN.Certificate.ReplayGluingRows.Bl\
    ock324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove324 v14203/EN.Certificate.ReplayGluin\
    gRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove619;v02182/EN.Certificate.Rep\
    layGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove36;v02108/EN.Certific\
    ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove36;v02240/EN.C\
    ertificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove36"

/-- The block column at an offset from column 000 in row 081. -/
noncomputable def Row081From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 081 from column 000. -/
abbrev Row081From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 81) (Row081From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row081From000Witnesses[j.val]?.getD []) (Row081From000[j.val]?.getD ([], [])).1 = true

theorem Row081From000Slice0Cell0 : Row081From000Claim (indexAfter (n := 95) 81 (indexFromSlice
    (0 : Fin ((14 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 81) (Row081From000Column (indexAfter
    (n := 95) 81 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template229
      (Row081From000Witnesses[(indexAfter (n := 95) 81 (indexFromSlice (0 : Fin ((14 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row081From000[(indexAfter (n := 95) 81 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row081From000Slice0Cell1 : Row081From000Claim (indexAfter (n := 95) 81 (indexFromSlice
    (0 : Fin ((14 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 81) (Row081From000Column (indexAfter
    (n := 95) 81 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template229
      (Row081From000Witnesses[(indexAfter (n := 95) 81 (indexFromSlice (0 : Fin ((14 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row081From000[(indexAfter (n := 95) 81 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row081From000Slice0Cell2 : Row081From000Claim (indexAfter (n := 95) 81 (indexFromSlice
    (0 : Fin ((14 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 81) (Row081From000Column (indexAfter
    (n := 95) 81 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template229
      (Row081From000Witnesses[(indexAfter (n := 95) 81 (indexFromSlice (0 : Fin ((14 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row081From000[(indexAfter (n := 95) 81 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row081From000Slice0Cell3 : Row081From000Claim (indexAfter (n := 95) 81 (indexFromSlice
    (0 : Fin ((14 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 81) (Row081From000Column (indexAfter
    (n := 95) 81 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template229
      (Row081From000Witnesses[(indexAfter (n := 95) 81 (indexFromSlice (0 : Fin ((14 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row081From000[(indexAfter (n := 95) 81 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row081From000Slice0Cell4 : Row081From000Claim (indexAfter (n := 95) 81 (indexFromSlice
    (0 : Fin ((14 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 81) (Row081From000Column (indexAfter
    (n := 95) 81 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template230
      (Row081From000Witnesses[(indexAfter (n := 95) 81 (indexFromSlice (0 : Fin ((14 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row081From000[(indexAfter (n := 95) 81 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row081From000Slice0Cell5 : Row081From000Claim (indexAfter (n := 95) 81 (indexFromSlice
    (0 : Fin ((14 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 81) (Row081From000Column (indexAfter
    (n := 95) 81 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template230
      (Row081From000Witnesses[(indexAfter (n := 95) 81 (indexFromSlice (0 : Fin ((14 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row081From000[(indexAfter (n := 95) 81 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row081From000Slice0Cell6 : Row081From000Claim (indexAfter (n := 95) 81 (indexFromSlice
    (0 : Fin ((14 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 81) (Row081From000Column (indexAfter
    (n := 95) 81 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template230
      (Row081From000Witnesses[(indexAfter (n := 95) 81 (indexFromSlice (0 : Fin ((14 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row081From000[(indexAfter (n := 95) 81 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row081From000Slice0Cell7 : Row081From000Claim (indexAfter (n := 95) 81 (indexFromSlice
    (0 : Fin ((14 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 81) (Row081From000Column (indexAfter
    (n := 95) 81 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template230
      (Row081From000Witnesses[(indexAfter (n := 95) 81 (indexFromSlice (0 : Fin ((14 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row081From000[(indexAfter (n := 95) 81 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row081From000Slice0Cell8 : Row081From000Claim (indexAfter (n := 95) 81 (indexFromSlice
    (0 : Fin ((14 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 81) (Row081From000Column (indexAfter
    (n := 95) 81 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template230
      (Row081From000Witnesses[(indexAfter (n := 95) 81 (indexFromSlice (0 : Fin ((14 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row081From000[(indexAfter (n := 95) 81 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row081From000Slice0Cell9 : Row081From000Claim (indexAfter (n := 95) 81 (indexFromSlice
    (0 : Fin ((14 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 81) (Row081From000Column (indexAfter
    (n := 95) 81 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template230
      (Row081From000Witnesses[(indexAfter (n := 95) 81 (indexFromSlice (0 : Fin ((14 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row081From000[(indexAfter (n := 95) 81 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row081From000Slice0Cell10 : Row081From000Claim (indexAfter (n := 95) 81 (indexFromSlice
    (0 : Fin ((14 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 81) (Row081From000Column (indexAfter
    (n := 95) 81 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template230
      (Row081From000Witnesses[(indexAfter (n := 95) 81 (indexFromSlice (0 : Fin ((14 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row081From000[(indexAfter (n := 95) 81 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row081From000Slice0Cell11 : Row081From000Claim (indexAfter (n := 95) 81 (indexFromSlice
    (0 : Fin ((14 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 81) (Row081From000Column (indexAfter
    (n := 95) 81 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template231
      (Row081From000Witnesses[(indexAfter (n := 95) 81 (indexFromSlice (0 : Fin ((14 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row081From000[(indexAfter (n := 95) 81 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row081From000Slice0Cell12 : Row081From000Claim (indexAfter (n := 95) 81 (indexFromSlice
    (0 : Fin ((14 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 81) (Row081From000Column (indexAfter
    (n := 95) 81 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template231
      (Row081From000Witnesses[(indexAfter (n := 95) 81 (indexFromSlice (0 : Fin ((14 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row081From000[(indexAfter (n := 95) 81 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row081From000Slice0Cell13 : Row081From000Claim (indexAfter (n := 95) 81 (indexFromSlice
    (0 : Fin ((14 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 81) (Row081From000Column (indexAfter
    (n := 95) 81 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template231
      (Row081From000Witnesses[(indexAfter (n := 95) 81 (indexFromSlice (0 : Fin ((14 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row081From000[(indexAfter (n := 95) 81 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row081From000Slice0 : ∀ j : Fin (indexSliceWidth 14 (0 : Fin ((14 + 15) / 16))),
    Row081From000Claim (indexAfter (n := 95) 81 (indexFromSlice (0 : Fin ((14 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row081From000Slice0Cell0
  · exact Row081From000Slice0Cell1
  · exact Row081From000Slice0Cell2
  · exact Row081From000Slice0Cell3
  · exact Row081From000Slice0Cell4
  · exact Row081From000Slice0Cell5
  · exact Row081From000Slice0Cell6
  · exact Row081From000Slice0Cell7
  · exact Row081From000Slice0Cell8
  · exact Row081From000Slice0Cell9
  · exact Row081From000Slice0Cell10
  · exact Row081From000Slice0Cell11
  · exact Row081From000Slice0Cell12
  · exact Row081From000Slice0Cell13

theorem Row081From000Tail : ∀ j : Fin 14, Row081From000Claim (indexAfter (n := 95) 81 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row081From000Slice0

theorem Row081From000Check : ∀ j : Fin 95, 81 ≤ j.val + 0 → Row081From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 81) Row081From000Tail j hupper


theorem Row081From000OK (j : Fin 95) (hupper : 81 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 81).val] = some F ∧
      decodeFlag root block.flags[(Row081From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row081From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row081From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block324.Rows080From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block324.Rows080From000

open EN.Certificate.ReplayGluingRows.Block324
    EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e



/-- The pattern keys and flag relabelings for row 082 starting at column 000. -/
noncomputable def Row082From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v09326 v1220\
    5;v09252 v12169;v09339 v12218;v13789 v14289;v13782 v14229;v13709 v14262;v13810 v14308;v13702 v\
    14151;v13650 v14090;v13749 v14197;v02166;v02087;v02219"

/-- The serialization and relabeling witnesses for row 082 from column 000. -/
noncomputable def Row082From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v09326/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove321 v122\
    05/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove\
    614;v09252/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.\
    maskMove322 v12169/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0004.maskMove616;v09339/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
    kMoves.Part0002.maskMove321 v12218/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
    6c6e.MaskMoves.Part0004.maskMove614;v13789/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
    c2abe0806c6e.MaskMoves.Part0002.maskMove323 v14289/EN.Certificate.ReplayGluingRows.Block324.Sh\
    aredRowsc2abe0806c6e.MaskMoves.Part0004.maskMove619;v13782/EN.Certificate.ReplayGluingRows.Blo\
    ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove324 v14229/EN.Certificate.ReplayGluing\
    Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove619;v13709/EN.Certificate.Repl\
    ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove323 v14262/EN.Certific\
    ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove619;v13810/EN.\
    Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove323 v1\
    4308/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMo\
    ve619;v13702/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
    2.maskMove324 v14151/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
    .Part0004.maskMove619;v13650/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
    askMoves.Part0002.maskMove324 v14090/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0004.maskMove619;v13749/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
    wsc2abe0806c6e.MaskMoves.Part0002.maskMove324 v14197/EN.Certificate.ReplayGluingRows.Block324.\
    SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove619;v02166/EN.Certificate.ReplayGluingRows.B\
    lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove36;v02087/EN.Certificate.ReplayGluin\
    gRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove36;v02219/EN.Certificate.Repl\
    ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove36"

/-- The block column at an offset from column 000 in row 082. -/
noncomputable def Row082From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 082 from column 000. -/
abbrev Row082From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 82) (Row082From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row082From000Witnesses[j.val]?.getD []) (Row082From000[j.val]?.getD ([], [])).1 = true

theorem Row082From000Slice0Cell0 : Row082From000Claim (indexAfter (n := 95) 82 (indexFromSlice
    (0 : Fin ((13 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 82) (Row082From000Column (indexAfter
    (n := 95) 82 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template229
      (Row082From000Witnesses[(indexAfter (n := 95) 82 (indexFromSlice (0 : Fin ((13 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row082From000[(indexAfter (n := 95) 82 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row082From000Slice0Cell1 : Row082From000Claim (indexAfter (n := 95) 82 (indexFromSlice
    (0 : Fin ((13 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 82) (Row082From000Column (indexAfter
    (n := 95) 82 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template229
      (Row082From000Witnesses[(indexAfter (n := 95) 82 (indexFromSlice (0 : Fin ((13 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row082From000[(indexAfter (n := 95) 82 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row082From000Slice0Cell2 : Row082From000Claim (indexAfter (n := 95) 82 (indexFromSlice
    (0 : Fin ((13 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 82) (Row082From000Column (indexAfter
    (n := 95) 82 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template229
      (Row082From000Witnesses[(indexAfter (n := 95) 82 (indexFromSlice (0 : Fin ((13 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row082From000[(indexAfter (n := 95) 82 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row082From000Slice0Cell3 : Row082From000Claim (indexAfter (n := 95) 82 (indexFromSlice
    (0 : Fin ((13 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 82) (Row082From000Column (indexAfter
    (n := 95) 82 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template230
      (Row082From000Witnesses[(indexAfter (n := 95) 82 (indexFromSlice (0 : Fin ((13 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row082From000[(indexAfter (n := 95) 82 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row082From000Slice0Cell4 : Row082From000Claim (indexAfter (n := 95) 82 (indexFromSlice
    (0 : Fin ((13 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 82) (Row082From000Column (indexAfter
    (n := 95) 82 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template230
      (Row082From000Witnesses[(indexAfter (n := 95) 82 (indexFromSlice (0 : Fin ((13 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row082From000[(indexAfter (n := 95) 82 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row082From000Slice0Cell5 : Row082From000Claim (indexAfter (n := 95) 82 (indexFromSlice
    (0 : Fin ((13 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 82) (Row082From000Column (indexAfter
    (n := 95) 82 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template230
      (Row082From000Witnesses[(indexAfter (n := 95) 82 (indexFromSlice (0 : Fin ((13 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row082From000[(indexAfter (n := 95) 82 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row082From000Slice0Cell6 : Row082From000Claim (indexAfter (n := 95) 82 (indexFromSlice
    (0 : Fin ((13 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 82) (Row082From000Column (indexAfter
    (n := 95) 82 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template230
      (Row082From000Witnesses[(indexAfter (n := 95) 82 (indexFromSlice (0 : Fin ((13 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row082From000[(indexAfter (n := 95) 82 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row082From000Slice0Cell7 : Row082From000Claim (indexAfter (n := 95) 82 (indexFromSlice
    (0 : Fin ((13 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 82) (Row082From000Column (indexAfter
    (n := 95) 82 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template230
      (Row082From000Witnesses[(indexAfter (n := 95) 82 (indexFromSlice (0 : Fin ((13 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row082From000[(indexAfter (n := 95) 82 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row082From000Slice0Cell8 : Row082From000Claim (indexAfter (n := 95) 82 (indexFromSlice
    (0 : Fin ((13 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 82) (Row082From000Column (indexAfter
    (n := 95) 82 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template230
      (Row082From000Witnesses[(indexAfter (n := 95) 82 (indexFromSlice (0 : Fin ((13 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row082From000[(indexAfter (n := 95) 82 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row082From000Slice0Cell9 : Row082From000Claim (indexAfter (n := 95) 82 (indexFromSlice
    (0 : Fin ((13 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 82) (Row082From000Column (indexAfter
    (n := 95) 82 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template230
      (Row082From000Witnesses[(indexAfter (n := 95) 82 (indexFromSlice (0 : Fin ((13 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row082From000[(indexAfter (n := 95) 82 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row082From000Slice0Cell10 : Row082From000Claim (indexAfter (n := 95) 82 (indexFromSlice
    (0 : Fin ((13 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 82) (Row082From000Column (indexAfter
    (n := 95) 82 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template231
      (Row082From000Witnesses[(indexAfter (n := 95) 82 (indexFromSlice (0 : Fin ((13 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row082From000[(indexAfter (n := 95) 82 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row082From000Slice0Cell11 : Row082From000Claim (indexAfter (n := 95) 82 (indexFromSlice
    (0 : Fin ((13 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 82) (Row082From000Column (indexAfter
    (n := 95) 82 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template231
      (Row082From000Witnesses[(indexAfter (n := 95) 82 (indexFromSlice (0 : Fin ((13 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row082From000[(indexAfter (n := 95) 82 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row082From000Slice0Cell12 : Row082From000Claim (indexAfter (n := 95) 82 (indexFromSlice
    (0 : Fin ((13 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 82) (Row082From000Column (indexAfter
    (n := 95) 82 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template231
      (Row082From000Witnesses[(indexAfter (n := 95) 82 (indexFromSlice (0 : Fin ((13 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row082From000[(indexAfter (n := 95) 82 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row082From000Slice0 : ∀ j : Fin (indexSliceWidth 13 (0 : Fin ((13 + 15) / 16))),
    Row082From000Claim (indexAfter (n := 95) 82 (indexFromSlice (0 : Fin ((13 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row082From000Slice0Cell0
  · exact Row082From000Slice0Cell1
  · exact Row082From000Slice0Cell2
  · exact Row082From000Slice0Cell3
  · exact Row082From000Slice0Cell4
  · exact Row082From000Slice0Cell5
  · exact Row082From000Slice0Cell6
  · exact Row082From000Slice0Cell7
  · exact Row082From000Slice0Cell8
  · exact Row082From000Slice0Cell9
  · exact Row082From000Slice0Cell10
  · exact Row082From000Slice0Cell11
  · exact Row082From000Slice0Cell12

theorem Row082From000Tail : ∀ j : Fin 13, Row082From000Claim (indexAfter (n := 95) 82 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row082From000Slice0

theorem Row082From000Check : ∀ j : Fin 95, 82 ≤ j.val + 0 → Row082From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 82) Row082From000Tail j hupper


theorem Row082From000OK (j : Fin 95) (hupper : 82 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 82).val] = some F ∧
      decodeFlag root block.flags[(Row082From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row082From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row082From000Check j hupper)



/-- The pattern keys and flag relabelings for row 083 starting at column 000. -/
noncomputable def Row083From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v09225 v121\
    44;v09266 v12175;v13730 v14255;v13742 v14216;v13669 v14249;v13749 v14276;v13688 v14137;v13636 \
    v14077;v13737 v14184;v02066;v02050;v02129"

/-- The serialization and relabeling witnesses for row 083 from column 000. -/
noncomputable def Row083From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v09225/EN.C\
    ertificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove321 v12\
    144/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMov\
    e618;v09266/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002\
    .maskMove321 v12175/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.\
    Part0004.maskMove617;v13730/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Ma\
    skMoves.Part0002.maskMove323 v14255/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe08\
    06c6e.MaskMoves.Part0004.maskMove620;v13742/EN.Certificate.ReplayGluingRows.Block324.SharedRow\
    sc2abe0806c6e.MaskMoves.Part0002.maskMove323 v14216/EN.Certificate.ReplayGluingRows.Block324.S\
    haredRowsc2abe0806c6e.MaskMoves.Part0004.maskMove620;v13669/EN.Certificate.ReplayGluingRows.Bl\
    ock324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove323 v14249/EN.Certificate.ReplayGluin\
    gRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove619;v13749/EN.Certificate.Rep\
    layGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove323 v14276/EN.Certifi\
    cate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove620;v13688/EN\
    .Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove324 v\
    14137/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskM\
    ove619;v13636/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part00\
    02.maskMove323 v14077/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMove\
    s.Part0004.maskMove620;v13737/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.\
    MaskMoves.Part0002.maskMove323 v14184/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe\
    0806c6e.MaskMoves.Part0004.maskMove620;v02066/EN.Certificate.ReplayGluingRows.Block324.SharedR\
    owsc2abe0806c6e.MaskMoves.Part0000.maskMove37;v02050/EN.Certificate.ReplayGluingRows.Block324.\
    SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove36;v02129/EN.Certificate.ReplayGluingRows.Bl\
    ock324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove37"

/-- The block column at an offset from column 000 in row 083. -/
noncomputable def Row083From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 083 from column 000. -/
abbrev Row083From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 83) (Row083From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row083From000Witnesses[j.val]?.getD []) (Row083From000[j.val]?.getD ([], [])).1 = true

theorem Row083From000Slice0Cell0 : Row083From000Claim (indexAfter (n := 95) 83 (indexFromSlice
    (0 : Fin ((12 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 83) (Row083From000Column (indexAfter
    (n := 95) 83 (indexFromSlice (0 : Fin ((12 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template229
      (Row083From000Witnesses[(indexAfter (n := 95) 83 (indexFromSlice (0 : Fin ((12 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row083From000[(indexAfter (n := 95) 83 (indexFromSlice (0 : Fin ((12 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row083From000Slice0Cell1 : Row083From000Claim (indexAfter (n := 95) 83 (indexFromSlice
    (0 : Fin ((12 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 83) (Row083From000Column (indexAfter
    (n := 95) 83 (indexFromSlice (0 : Fin ((12 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template229
      (Row083From000Witnesses[(indexAfter (n := 95) 83 (indexFromSlice (0 : Fin ((12 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row083From000[(indexAfter (n := 95) 83 (indexFromSlice (0 : Fin ((12 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row083From000Slice0Cell2 : Row083From000Claim (indexAfter (n := 95) 83 (indexFromSlice
    (0 : Fin ((12 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 83) (Row083From000Column (indexAfter
    (n := 95) 83 (indexFromSlice (0 : Fin ((12 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template230
      (Row083From000Witnesses[(indexAfter (n := 95) 83 (indexFromSlice (0 : Fin ((12 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row083From000[(indexAfter (n := 95) 83 (indexFromSlice (0 : Fin ((12 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row083From000Slice0Cell3 : Row083From000Claim (indexAfter (n := 95) 83 (indexFromSlice
    (0 : Fin ((12 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 83) (Row083From000Column (indexAfter
    (n := 95) 83 (indexFromSlice (0 : Fin ((12 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template230
      (Row083From000Witnesses[(indexAfter (n := 95) 83 (indexFromSlice (0 : Fin ((12 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row083From000[(indexAfter (n := 95) 83 (indexFromSlice (0 : Fin ((12 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row083From000Slice0Cell4 : Row083From000Claim (indexAfter (n := 95) 83 (indexFromSlice
    (0 : Fin ((12 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 83) (Row083From000Column (indexAfter
    (n := 95) 83 (indexFromSlice (0 : Fin ((12 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template230
      (Row083From000Witnesses[(indexAfter (n := 95) 83 (indexFromSlice (0 : Fin ((12 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row083From000[(indexAfter (n := 95) 83 (indexFromSlice (0 : Fin ((12 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row083From000Slice0Cell5 : Row083From000Claim (indexAfter (n := 95) 83 (indexFromSlice
    (0 : Fin ((12 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 83) (Row083From000Column (indexAfter
    (n := 95) 83 (indexFromSlice (0 : Fin ((12 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template230
      (Row083From000Witnesses[(indexAfter (n := 95) 83 (indexFromSlice (0 : Fin ((12 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row083From000[(indexAfter (n := 95) 83 (indexFromSlice (0 : Fin ((12 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row083From000Slice0Cell6 : Row083From000Claim (indexAfter (n := 95) 83 (indexFromSlice
    (0 : Fin ((12 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 83) (Row083From000Column (indexAfter
    (n := 95) 83 (indexFromSlice (0 : Fin ((12 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template230
      (Row083From000Witnesses[(indexAfter (n := 95) 83 (indexFromSlice (0 : Fin ((12 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row083From000[(indexAfter (n := 95) 83 (indexFromSlice (0 : Fin ((12 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row083From000Slice0Cell7 : Row083From000Claim (indexAfter (n := 95) 83 (indexFromSlice
    (0 : Fin ((12 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 83) (Row083From000Column (indexAfter
    (n := 95) 83 (indexFromSlice (0 : Fin ((12 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template230
      (Row083From000Witnesses[(indexAfter (n := 95) 83 (indexFromSlice (0 : Fin ((12 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row083From000[(indexAfter (n := 95) 83 (indexFromSlice (0 : Fin ((12 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row083From000Slice0Cell8 : Row083From000Claim (indexAfter (n := 95) 83 (indexFromSlice
    (0 : Fin ((12 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 83) (Row083From000Column (indexAfter
    (n := 95) 83 (indexFromSlice (0 : Fin ((12 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template230
      (Row083From000Witnesses[(indexAfter (n := 95) 83 (indexFromSlice (0 : Fin ((12 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row083From000[(indexAfter (n := 95) 83 (indexFromSlice (0 : Fin ((12 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row083From000Slice0Cell9 : Row083From000Claim (indexAfter (n := 95) 83 (indexFromSlice
    (0 : Fin ((12 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 83) (Row083From000Column (indexAfter
    (n := 95) 83 (indexFromSlice (0 : Fin ((12 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template231
      (Row083From000Witnesses[(indexAfter (n := 95) 83 (indexFromSlice (0 : Fin ((12 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row083From000[(indexAfter (n := 95) 83 (indexFromSlice (0 : Fin ((12 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row083From000Slice0Cell10 : Row083From000Claim (indexAfter (n := 95) 83 (indexFromSlice
    (0 : Fin ((12 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 83) (Row083From000Column (indexAfter
    (n := 95) 83 (indexFromSlice (0 : Fin ((12 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template231
      (Row083From000Witnesses[(indexAfter (n := 95) 83 (indexFromSlice (0 : Fin ((12 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row083From000[(indexAfter (n := 95) 83 (indexFromSlice (0 : Fin ((12 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row083From000Slice0Cell11 : Row083From000Claim (indexAfter (n := 95) 83 (indexFromSlice
    (0 : Fin ((12 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 83) (Row083From000Column (indexAfter
    (n := 95) 83 (indexFromSlice (0 : Fin ((12 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template231
      (Row083From000Witnesses[(indexAfter (n := 95) 83 (indexFromSlice (0 : Fin ((12 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row083From000[(indexAfter (n := 95) 83 (indexFromSlice (0 : Fin ((12 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row083From000Slice0 : ∀ j : Fin (indexSliceWidth 12 (0 : Fin ((12 + 15) / 16))),
    Row083From000Claim (indexAfter (n := 95) 83 (indexFromSlice (0 : Fin ((12 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row083From000Slice0Cell0
  · exact Row083From000Slice0Cell1
  · exact Row083From000Slice0Cell2
  · exact Row083From000Slice0Cell3
  · exact Row083From000Slice0Cell4
  · exact Row083From000Slice0Cell5
  · exact Row083From000Slice0Cell6
  · exact Row083From000Slice0Cell7
  · exact Row083From000Slice0Cell8
  · exact Row083From000Slice0Cell9
  · exact Row083From000Slice0Cell10
  · exact Row083From000Slice0Cell11

theorem Row083From000Tail : ∀ j : Fin 12, Row083From000Claim (indexAfter (n := 95) 83 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row083From000Slice0

theorem Row083From000Check : ∀ j : Fin 95, 83 ≤ j.val + 0 → Row083From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 83) Row083From000Tail j hupper


theorem Row083From000OK (j : Fin 95) (hupper : 83 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 83).val] = some F ∧
      decodeFlag root block.flags[(Row083From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row083From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row083From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block324.Rows080From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block324.Rows080From000

open EN.Certificate.ReplayGluingRows.Block324
    EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e



/-- The pattern keys and flag relabelings for row 084 starting at column 000. -/
noncomputable def Row084From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v09353 v12\
    230;v13796 v14295;v13796 v14235;v13716 v14276;v13815 v14322;v13716 v14165;v13657 v14096;v1376\
    3 v14203;v02182;v02129;v02261"

/-- The serialization and relabeling witnesses for row 084 from column 000. -/
noncomputable def Row084From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v09353/EN.\
    Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove321 v1\
    2230/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMo\
    ve618;v13796/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
    2.maskMove323 v14295/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
    .Part0004.maskMove620;v13796/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
    askMoves.Part0002.maskMove324 v14235/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0004.maskMove620;v13716/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
    wsc2abe0806c6e.MaskMoves.Part0002.maskMove323 v14276/EN.Certificate.ReplayGluingRows.Block324.\
    SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove619;v13815/EN.Certificate.ReplayGluingRows.B\
    lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove323 v14322/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove619;v13716/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove324 v14165/EN.Certif\
    icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove619;v13657/E\
    N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove323 \
    v14096/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.mask\
    Move620;v13763/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
    002.maskMove324 v14203/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
    es.Part0004.maskMove620;v02182/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
    .MaskMoves.Part0000.maskMove37;v02129/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe\
    0806c6e.MaskMoves.Part0000.maskMove36;v02261/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
    wsc2abe0806c6e.MaskMoves.Part0000.maskMove36"

/-- The block column at an offset from column 000 in row 084. -/
noncomputable def Row084From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 084 from column 000. -/
abbrev Row084From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 84) (Row084From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row084From000Witnesses[j.val]?.getD []) (Row084From000[j.val]?.getD ([], [])).1 = true

theorem Row084From000Slice0Cell0 : Row084From000Claim (indexAfter (n := 95) 84 (indexFromSlice
    (0 : Fin ((11 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 84) (Row084From000Column (indexAfter
    (n := 95) 84 (indexFromSlice (0 : Fin ((11 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template229
      (Row084From000Witnesses[(indexAfter (n := 95) 84 (indexFromSlice (0 : Fin ((11 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row084From000[(indexAfter (n := 95) 84 (indexFromSlice (0 : Fin ((11 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row084From000Slice0Cell1 : Row084From000Claim (indexAfter (n := 95) 84 (indexFromSlice
    (0 : Fin ((11 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 84) (Row084From000Column (indexAfter
    (n := 95) 84 (indexFromSlice (0 : Fin ((11 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template230
      (Row084From000Witnesses[(indexAfter (n := 95) 84 (indexFromSlice (0 : Fin ((11 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row084From000[(indexAfter (n := 95) 84 (indexFromSlice (0 : Fin ((11 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row084From000Slice0Cell2 : Row084From000Claim (indexAfter (n := 95) 84 (indexFromSlice
    (0 : Fin ((11 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 84) (Row084From000Column (indexAfter
    (n := 95) 84 (indexFromSlice (0 : Fin ((11 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template230
      (Row084From000Witnesses[(indexAfter (n := 95) 84 (indexFromSlice (0 : Fin ((11 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row084From000[(indexAfter (n := 95) 84 (indexFromSlice (0 : Fin ((11 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row084From000Slice0Cell3 : Row084From000Claim (indexAfter (n := 95) 84 (indexFromSlice
    (0 : Fin ((11 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 84) (Row084From000Column (indexAfter
    (n := 95) 84 (indexFromSlice (0 : Fin ((11 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template230
      (Row084From000Witnesses[(indexAfter (n := 95) 84 (indexFromSlice (0 : Fin ((11 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row084From000[(indexAfter (n := 95) 84 (indexFromSlice (0 : Fin ((11 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row084From000Slice0Cell4 : Row084From000Claim (indexAfter (n := 95) 84 (indexFromSlice
    (0 : Fin ((11 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 84) (Row084From000Column (indexAfter
    (n := 95) 84 (indexFromSlice (0 : Fin ((11 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template230
      (Row084From000Witnesses[(indexAfter (n := 95) 84 (indexFromSlice (0 : Fin ((11 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row084From000[(indexAfter (n := 95) 84 (indexFromSlice (0 : Fin ((11 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row084From000Slice0Cell5 : Row084From000Claim (indexAfter (n := 95) 84 (indexFromSlice
    (0 : Fin ((11 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 84) (Row084From000Column (indexAfter
    (n := 95) 84 (indexFromSlice (0 : Fin ((11 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template230
      (Row084From000Witnesses[(indexAfter (n := 95) 84 (indexFromSlice (0 : Fin ((11 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row084From000[(indexAfter (n := 95) 84 (indexFromSlice (0 : Fin ((11 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row084From000Slice0Cell6 : Row084From000Claim (indexAfter (n := 95) 84 (indexFromSlice
    (0 : Fin ((11 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 84) (Row084From000Column (indexAfter
    (n := 95) 84 (indexFromSlice (0 : Fin ((11 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template230
      (Row084From000Witnesses[(indexAfter (n := 95) 84 (indexFromSlice (0 : Fin ((11 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row084From000[(indexAfter (n := 95) 84 (indexFromSlice (0 : Fin ((11 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row084From000Slice0Cell7 : Row084From000Claim (indexAfter (n := 95) 84 (indexFromSlice
    (0 : Fin ((11 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 84) (Row084From000Column (indexAfter
    (n := 95) 84 (indexFromSlice (0 : Fin ((11 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template230
      (Row084From000Witnesses[(indexAfter (n := 95) 84 (indexFromSlice (0 : Fin ((11 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row084From000[(indexAfter (n := 95) 84 (indexFromSlice (0 : Fin ((11 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row084From000Slice0Cell8 : Row084From000Claim (indexAfter (n := 95) 84 (indexFromSlice
    (0 : Fin ((11 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 84) (Row084From000Column (indexAfter
    (n := 95) 84 (indexFromSlice (0 : Fin ((11 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template231
      (Row084From000Witnesses[(indexAfter (n := 95) 84 (indexFromSlice (0 : Fin ((11 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row084From000[(indexAfter (n := 95) 84 (indexFromSlice (0 : Fin ((11 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row084From000Slice0Cell9 : Row084From000Claim (indexAfter (n := 95) 84 (indexFromSlice
    (0 : Fin ((11 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 84) (Row084From000Column (indexAfter
    (n := 95) 84 (indexFromSlice (0 : Fin ((11 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template231
      (Row084From000Witnesses[(indexAfter (n := 95) 84 (indexFromSlice (0 : Fin ((11 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row084From000[(indexAfter (n := 95) 84 (indexFromSlice (0 : Fin ((11 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row084From000Slice0Cell10 : Row084From000Claim (indexAfter (n := 95) 84 (indexFromSlice
    (0 : Fin ((11 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 84) (Row084From000Column (indexAfter
    (n := 95) 84 (indexFromSlice (0 : Fin ((11 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template231
      (Row084From000Witnesses[(indexAfter (n := 95) 84 (indexFromSlice (0 : Fin ((11 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row084From000[(indexAfter (n := 95) 84 (indexFromSlice (0 : Fin ((11 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row084From000Slice0 : ∀ j : Fin (indexSliceWidth 11 (0 : Fin ((11 + 15) / 16))),
    Row084From000Claim (indexAfter (n := 95) 84 (indexFromSlice (0 : Fin ((11 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row084From000Slice0Cell0
  · exact Row084From000Slice0Cell1
  · exact Row084From000Slice0Cell2
  · exact Row084From000Slice0Cell3
  · exact Row084From000Slice0Cell4
  · exact Row084From000Slice0Cell5
  · exact Row084From000Slice0Cell6
  · exact Row084From000Slice0Cell7
  · exact Row084From000Slice0Cell8
  · exact Row084From000Slice0Cell9
  · exact Row084From000Slice0Cell10

theorem Row084From000Tail : ∀ j : Fin 11, Row084From000Claim (indexAfter (n := 95) 84 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row084From000Slice0

theorem Row084From000Check : ∀ j : Fin 95, 84 ≤ j.val + 0 → Row084From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 84) Row084From000Tail j hupper


theorem Row084From000OK (j : Fin 95) (hupper : 84 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 84).val] = some F ∧
      decodeFlag root block.flags[(Row084From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row084From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row084From000Check j hupper)



/-- The pattern keys and flag relabelings for row 085 starting at column 000. -/
noncomputable def Row085From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v15251 v1\
    5413;v15235 v15397;v15245 v15407;v15257 v15419;v15192 v15354;v15184 v15346;v15227 v15389;v0305\
    6;v03035;v03077"

/-- The serialization and relabeling witnesses for row 085 from column 000. -/
noncomputable def Row085From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v15251/EN\
    .Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove327 v\
    15413/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskM\
    ove623;v15235/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part00\
    02.maskMove326 v15397/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMove\
    s.Part0004.maskMove622;v15245/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.\
    MaskMoves.Part0002.maskMove327 v15407/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe\
    0806c6e.MaskMoves.Part0004.maskMove623;v15257/EN.Certificate.ReplayGluingRows.Block324.SharedR\
    owsc2abe0806c6e.MaskMoves.Part0002.maskMove327 v15419/EN.Certificate.ReplayGluingRows.Block324\
    .SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove623;v15192/EN.Certificate.ReplayGluingRows.\
    Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove326 v15354/EN.Certificate.ReplayGlu\
    ingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove622;v15184/EN.Certificate.R\
    eplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove328 v15346/EN.Certi\
    ficate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove624;v15227/\
    EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove32\
    8 v15389/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.ma\
    skMove624;v03056/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0000.maskMove39;v03035/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMo\
    ves.Part0000.maskMove39;v03077/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
    .MaskMoves.Part0000.maskMove39"

/-- The block column at an offset from column 000 in row 085. -/
noncomputable def Row085From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 085 from column 000. -/
abbrev Row085From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 85) (Row085From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row085From000Witnesses[j.val]?.getD []) (Row085From000[j.val]?.getD ([], [])).1 = true

theorem Row085From000Slice0Cell0 : Row085From000Claim (indexAfter (n := 95) 85 (indexFromSlice
    (0 : Fin ((10 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 85) (Row085From000Column (indexAfter
    (n := 95) 85 (indexFromSlice (0 : Fin ((10 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template232
      (Row085From000Witnesses[(indexAfter (n := 95) 85 (indexFromSlice (0 : Fin ((10 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row085From000[(indexAfter (n := 95) 85 (indexFromSlice (0 : Fin ((10 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row085From000Slice0Cell1 : Row085From000Claim (indexAfter (n := 95) 85 (indexFromSlice
    (0 : Fin ((10 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 85) (Row085From000Column (indexAfter
    (n := 95) 85 (indexFromSlice (0 : Fin ((10 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template232
      (Row085From000Witnesses[(indexAfter (n := 95) 85 (indexFromSlice (0 : Fin ((10 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row085From000[(indexAfter (n := 95) 85 (indexFromSlice (0 : Fin ((10 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row085From000Slice0Cell2 : Row085From000Claim (indexAfter (n := 95) 85 (indexFromSlice
    (0 : Fin ((10 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 85) (Row085From000Column (indexAfter
    (n := 95) 85 (indexFromSlice (0 : Fin ((10 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template232
      (Row085From000Witnesses[(indexAfter (n := 95) 85 (indexFromSlice (0 : Fin ((10 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row085From000[(indexAfter (n := 95) 85 (indexFromSlice (0 : Fin ((10 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row085From000Slice0Cell3 : Row085From000Claim (indexAfter (n := 95) 85 (indexFromSlice
    (0 : Fin ((10 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 85) (Row085From000Column (indexAfter
    (n := 95) 85 (indexFromSlice (0 : Fin ((10 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template232
      (Row085From000Witnesses[(indexAfter (n := 95) 85 (indexFromSlice (0 : Fin ((10 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row085From000[(indexAfter (n := 95) 85 (indexFromSlice (0 : Fin ((10 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row085From000Slice0Cell4 : Row085From000Claim (indexAfter (n := 95) 85 (indexFromSlice
    (0 : Fin ((10 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 85) (Row085From000Column (indexAfter
    (n := 95) 85 (indexFromSlice (0 : Fin ((10 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template232
      (Row085From000Witnesses[(indexAfter (n := 95) 85 (indexFromSlice (0 : Fin ((10 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row085From000[(indexAfter (n := 95) 85 (indexFromSlice (0 : Fin ((10 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row085From000Slice0Cell5 : Row085From000Claim (indexAfter (n := 95) 85 (indexFromSlice
    (0 : Fin ((10 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 85) (Row085From000Column (indexAfter
    (n := 95) 85 (indexFromSlice (0 : Fin ((10 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template232
      (Row085From000Witnesses[(indexAfter (n := 95) 85 (indexFromSlice (0 : Fin ((10 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row085From000[(indexAfter (n := 95) 85 (indexFromSlice (0 : Fin ((10 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row085From000Slice0Cell6 : Row085From000Claim (indexAfter (n := 95) 85 (indexFromSlice
    (0 : Fin ((10 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 85) (Row085From000Column (indexAfter
    (n := 95) 85 (indexFromSlice (0 : Fin ((10 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template232
      (Row085From000Witnesses[(indexAfter (n := 95) 85 (indexFromSlice (0 : Fin ((10 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row085From000[(indexAfter (n := 95) 85 (indexFromSlice (0 : Fin ((10 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row085From000Slice0Cell7 : Row085From000Claim (indexAfter (n := 95) 85 (indexFromSlice
    (0 : Fin ((10 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 85) (Row085From000Column (indexAfter
    (n := 95) 85 (indexFromSlice (0 : Fin ((10 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template233
      (Row085From000Witnesses[(indexAfter (n := 95) 85 (indexFromSlice (0 : Fin ((10 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row085From000[(indexAfter (n := 95) 85 (indexFromSlice (0 : Fin ((10 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row085From000Slice0Cell8 : Row085From000Claim (indexAfter (n := 95) 85 (indexFromSlice
    (0 : Fin ((10 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 85) (Row085From000Column (indexAfter
    (n := 95) 85 (indexFromSlice (0 : Fin ((10 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template233
      (Row085From000Witnesses[(indexAfter (n := 95) 85 (indexFromSlice (0 : Fin ((10 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row085From000[(indexAfter (n := 95) 85 (indexFromSlice (0 : Fin ((10 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row085From000Slice0Cell9 : Row085From000Claim (indexAfter (n := 95) 85 (indexFromSlice
    (0 : Fin ((10 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 85) (Row085From000Column (indexAfter
    (n := 95) 85 (indexFromSlice (0 : Fin ((10 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template233
      (Row085From000Witnesses[(indexAfter (n := 95) 85 (indexFromSlice (0 : Fin ((10 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row085From000[(indexAfter (n := 95) 85 (indexFromSlice (0 : Fin ((10 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row085From000Slice0 : ∀ j : Fin (indexSliceWidth 10 (0 : Fin ((10 + 15) / 16))),
    Row085From000Claim (indexAfter (n := 95) 85 (indexFromSlice (0 : Fin ((10 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row085From000Slice0Cell0
  · exact Row085From000Slice0Cell1
  · exact Row085From000Slice0Cell2
  · exact Row085From000Slice0Cell3
  · exact Row085From000Slice0Cell4
  · exact Row085From000Slice0Cell5
  · exact Row085From000Slice0Cell6
  · exact Row085From000Slice0Cell7
  · exact Row085From000Slice0Cell8
  · exact Row085From000Slice0Cell9

theorem Row085From000Tail : ∀ j : Fin 10, Row085From000Claim (indexAfter (n := 95) 85 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row085From000Slice0

theorem Row085From000Check : ∀ j : Fin 95, 85 ≤ j.val + 0 → Row085From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 85) Row085From000Tail j hupper


theorem Row085From000OK (j : Fin 95) (hupper : 85 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 85).val] = some F ∧
      decodeFlag root block.flags[(Row085From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row085From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row085From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block324.Rows080From000
end
end
end

/- ENReplay.Batches.GluingBlock324.B0010 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block324.Rows080From000

open EN.Certificate.ReplayGluingRows.Block324
    EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e



/-- The pattern keys and flag relabelings for row 086 starting at column 000. -/
noncomputable def Row086From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v15211 v\
    15373;v15221 v15383;v15228 v15390;v15164 v15326;v15170 v15332;v15216 v15378;v03003;v02961;v029\
    82"

/-- The serialization and relabeling witnesses for row 086 from column 000. -/
noncomputable def Row086From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v15\
      211/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.m\
      askMove325 v15373/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMo\
      ves.Part0004.maskMove621;v15221/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe\
      0806c6e.MaskMoves.Part0002.maskMove325 v15383/EN.Certificate.ReplayGluingRows.Block324.S\
      haredRowsc2abe0806c6e.MaskMoves.Part0004.maskMove621;v15228/EN.Certificate.ReplayGluingR\
      ows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove325 v15390/EN.Certificate\
      .ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove621;v15164/\
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskM\
      ove326 v15326/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.\
      Part0004.maskMove622;v15170/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806\
      c6e.MaskMoves.Part0002.maskMove328 v15332/EN.Certificate.ReplayGluingRows.Block324.Share\
      dRowsc2abe0806c6e.MaskMoves.Part0004.maskMove624;v15216/EN.Certificate.ReplayGluingRows.\
      Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove328 v15378/EN.Certificate.Rep\
      layGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove624;v03003/EN.C\
      ertificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove3\
      8;v02961/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
      000.maskMove38;v02982/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Ma\
      skMoves.Part0000.maskMove38"

/-- The block column at an offset from column 000 in row 086. -/
noncomputable def Row086From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 086 from column 000. -/
abbrev Row086From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 86) (Row086From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row086From000Witnesses[j.val]?.getD []) (Row086From000[j.val]?.getD ([], [])).1 = true

theorem Row086From000Slice0Cell0 : Row086From000Claim (indexAfter (n := 95) 86 (indexFromSlice
    (0 : Fin ((9 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 86) (Row086From000Column (indexAfter
    (n := 95) 86 (indexFromSlice (0 : Fin ((9 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template232
      (Row086From000Witnesses[(indexAfter (n := 95) 86 (indexFromSlice (0 : Fin ((9 + 15) / 16))
        ⟨0, by decide⟩)).val]?.getD [])
      (Row086From000[(indexAfter (n := 95) 86 (indexFromSlice (0 : Fin ((9 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row086From000Slice0Cell1 : Row086From000Claim (indexAfter (n := 95) 86 (indexFromSlice
    (0 : Fin ((9 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 86) (Row086From000Column (indexAfter
    (n := 95) 86 (indexFromSlice (0 : Fin ((9 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template232
      (Row086From000Witnesses[(indexAfter (n := 95) 86 (indexFromSlice (0 : Fin ((9 + 15) / 16))
        ⟨1, by decide⟩)).val]?.getD [])
      (Row086From000[(indexAfter (n := 95) 86 (indexFromSlice (0 : Fin ((9 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row086From000Slice0Cell2 : Row086From000Claim (indexAfter (n := 95) 86 (indexFromSlice
    (0 : Fin ((9 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 86) (Row086From000Column (indexAfter
    (n := 95) 86 (indexFromSlice (0 : Fin ((9 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template232
      (Row086From000Witnesses[(indexAfter (n := 95) 86 (indexFromSlice (0 : Fin ((9 + 15) / 16))
        ⟨2, by decide⟩)).val]?.getD [])
      (Row086From000[(indexAfter (n := 95) 86 (indexFromSlice (0 : Fin ((9 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row086From000Slice0Cell3 : Row086From000Claim (indexAfter (n := 95) 86 (indexFromSlice
    (0 : Fin ((9 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 86) (Row086From000Column (indexAfter
    (n := 95) 86 (indexFromSlice (0 : Fin ((9 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template232
      (Row086From000Witnesses[(indexAfter (n := 95) 86 (indexFromSlice (0 : Fin ((9 + 15) / 16))
        ⟨3, by decide⟩)).val]?.getD [])
      (Row086From000[(indexAfter (n := 95) 86 (indexFromSlice (0 : Fin ((9 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row086From000Slice0Cell4 : Row086From000Claim (indexAfter (n := 95) 86 (indexFromSlice
    (0 : Fin ((9 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 86) (Row086From000Column (indexAfter
    (n := 95) 86 (indexFromSlice (0 : Fin ((9 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template232
      (Row086From000Witnesses[(indexAfter (n := 95) 86 (indexFromSlice (0 : Fin ((9 + 15) / 16))
        ⟨4, by decide⟩)).val]?.getD [])
      (Row086From000[(indexAfter (n := 95) 86 (indexFromSlice (0 : Fin ((9 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row086From000Slice0Cell5 : Row086From000Claim (indexAfter (n := 95) 86 (indexFromSlice
    (0 : Fin ((9 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 86) (Row086From000Column (indexAfter
    (n := 95) 86 (indexFromSlice (0 : Fin ((9 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template232
      (Row086From000Witnesses[(indexAfter (n := 95) 86 (indexFromSlice (0 : Fin ((9 + 15) / 16))
        ⟨5, by decide⟩)).val]?.getD [])
      (Row086From000[(indexAfter (n := 95) 86 (indexFromSlice (0 : Fin ((9 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row086From000Slice0Cell6 : Row086From000Claim (indexAfter (n := 95) 86 (indexFromSlice
    (0 : Fin ((9 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 86) (Row086From000Column (indexAfter
    (n := 95) 86 (indexFromSlice (0 : Fin ((9 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template233
      (Row086From000Witnesses[(indexAfter (n := 95) 86 (indexFromSlice (0 : Fin ((9 + 15) / 16))
        ⟨6, by decide⟩)).val]?.getD [])
      (Row086From000[(indexAfter (n := 95) 86 (indexFromSlice (0 : Fin ((9 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row086From000Slice0Cell7 : Row086From000Claim (indexAfter (n := 95) 86 (indexFromSlice
    (0 : Fin ((9 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 86) (Row086From000Column (indexAfter
    (n := 95) 86 (indexFromSlice (0 : Fin ((9 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template233
      (Row086From000Witnesses[(indexAfter (n := 95) 86 (indexFromSlice (0 : Fin ((9 + 15) / 16))
        ⟨7, by decide⟩)).val]?.getD [])
      (Row086From000[(indexAfter (n := 95) 86 (indexFromSlice (0 : Fin ((9 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row086From000Slice0Cell8 : Row086From000Claim (indexAfter (n := 95) 86 (indexFromSlice
    (0 : Fin ((9 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 86) (Row086From000Column (indexAfter
    (n := 95) 86 (indexFromSlice (0 : Fin ((9 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template233
      (Row086From000Witnesses[(indexAfter (n := 95) 86 (indexFromSlice (0 : Fin ((9 + 15) / 16))
        ⟨8, by decide⟩)).val]?.getD [])
      (Row086From000[(indexAfter (n := 95) 86 (indexFromSlice (0 : Fin ((9 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row086From000Slice0 : ∀ j : Fin (indexSliceWidth 9 (0 : Fin ((9 + 15) / 16))),
    Row086From000Claim (indexAfter (n := 95) 86 (indexFromSlice (0 : Fin ((9 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row086From000Slice0Cell0
  · exact Row086From000Slice0Cell1
  · exact Row086From000Slice0Cell2
  · exact Row086From000Slice0Cell3
  · exact Row086From000Slice0Cell4
  · exact Row086From000Slice0Cell5
  · exact Row086From000Slice0Cell6
  · exact Row086From000Slice0Cell7
  · exact Row086From000Slice0Cell8

theorem Row086From000Tail : ∀ j : Fin 9, Row086From000Claim (indexAfter (n := 95) 86 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row086From000Slice0

theorem Row086From000Check : ∀ j : Fin 95, 86 ≤ j.val + 0 → Row086From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 86) Row086From000Tail j hupper


theorem Row086From000OK (j : Fin 95) (hupper : 86 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 86).val] = some F ∧
      decodeFlag root block.flags[(Row086From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row086From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row086From000Check j hupper)



/-- The pattern keys and flag relabelings for row 087 starting at column 000. -/
noncomputable def Row087From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v15241 \
    v15403;v15246 v15408;v15178 v15340;v15177 v15339;v15220 v15382;v03035;v03022;v03037"

/-- The serialization and relabeling witnesses for row 087 from column 000. -/
noncomputable def Row087From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v15241/\
    EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove32\
    7 v15403/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.ma\
    skMove623;v15246/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0002.maskMove325 v15408/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0004.maskMove621;v15178/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0002.maskMove326 v15340/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0004.maskMove622;v15177/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0002.maskMove328 v15339/EN.Certificate.ReplayGluingRows.Block\
    324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove624;v15220/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove328 v15382/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove624;v03035/EN.Certificat\
    e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove39;v03022/EN.Cer\
    tificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove39;v03037\
    /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove38"

/-- The block column at an offset from column 000 in row 087. -/
noncomputable def Row087From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 087 from column 000. -/
abbrev Row087From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 87) (Row087From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row087From000Witnesses[j.val]?.getD []) (Row087From000[j.val]?.getD ([], [])).1 = true

theorem Row087From000Slice0Cell0 : Row087From000Claim (indexAfter (n := 95) 87 (indexFromSlice
    (0 : Fin ((8 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 87) (Row087From000Column (indexAfter
    (n := 95) 87 (indexFromSlice (0 : Fin ((8 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template232
      (Row087From000Witnesses[(indexAfter (n := 95) 87 (indexFromSlice (0 : Fin ((8 + 15) / 16))
        ⟨0, by decide⟩)).val]?.getD [])
      (Row087From000[(indexAfter (n := 95) 87 (indexFromSlice (0 : Fin ((8 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row087From000Slice0Cell1 : Row087From000Claim (indexAfter (n := 95) 87 (indexFromSlice
    (0 : Fin ((8 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 87) (Row087From000Column (indexAfter
    (n := 95) 87 (indexFromSlice (0 : Fin ((8 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template232
      (Row087From000Witnesses[(indexAfter (n := 95) 87 (indexFromSlice (0 : Fin ((8 + 15) / 16))
        ⟨1, by decide⟩)).val]?.getD [])
      (Row087From000[(indexAfter (n := 95) 87 (indexFromSlice (0 : Fin ((8 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row087From000Slice0Cell2 : Row087From000Claim (indexAfter (n := 95) 87 (indexFromSlice
    (0 : Fin ((8 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 87) (Row087From000Column (indexAfter
    (n := 95) 87 (indexFromSlice (0 : Fin ((8 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template232
      (Row087From000Witnesses[(indexAfter (n := 95) 87 (indexFromSlice (0 : Fin ((8 + 15) / 16))
        ⟨2, by decide⟩)).val]?.getD [])
      (Row087From000[(indexAfter (n := 95) 87 (indexFromSlice (0 : Fin ((8 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row087From000Slice0Cell3 : Row087From000Claim (indexAfter (n := 95) 87 (indexFromSlice
    (0 : Fin ((8 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 87) (Row087From000Column (indexAfter
    (n := 95) 87 (indexFromSlice (0 : Fin ((8 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template232
      (Row087From000Witnesses[(indexAfter (n := 95) 87 (indexFromSlice (0 : Fin ((8 + 15) / 16))
        ⟨3, by decide⟩)).val]?.getD [])
      (Row087From000[(indexAfter (n := 95) 87 (indexFromSlice (0 : Fin ((8 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row087From000Slice0Cell4 : Row087From000Claim (indexAfter (n := 95) 87 (indexFromSlice
    (0 : Fin ((8 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 87) (Row087From000Column (indexAfter
    (n := 95) 87 (indexFromSlice (0 : Fin ((8 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template232
      (Row087From000Witnesses[(indexAfter (n := 95) 87 (indexFromSlice (0 : Fin ((8 + 15) / 16))
        ⟨4, by decide⟩)).val]?.getD [])
      (Row087From000[(indexAfter (n := 95) 87 (indexFromSlice (0 : Fin ((8 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row087From000Slice0Cell5 : Row087From000Claim (indexAfter (n := 95) 87 (indexFromSlice
    (0 : Fin ((8 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 87) (Row087From000Column (indexAfter
    (n := 95) 87 (indexFromSlice (0 : Fin ((8 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template233
      (Row087From000Witnesses[(indexAfter (n := 95) 87 (indexFromSlice (0 : Fin ((8 + 15) / 16))
        ⟨5, by decide⟩)).val]?.getD [])
      (Row087From000[(indexAfter (n := 95) 87 (indexFromSlice (0 : Fin ((8 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row087From000Slice0Cell6 : Row087From000Claim (indexAfter (n := 95) 87 (indexFromSlice
    (0 : Fin ((8 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 87) (Row087From000Column (indexAfter
    (n := 95) 87 (indexFromSlice (0 : Fin ((8 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template233
      (Row087From000Witnesses[(indexAfter (n := 95) 87 (indexFromSlice (0 : Fin ((8 + 15) / 16))
        ⟨6, by decide⟩)).val]?.getD [])
      (Row087From000[(indexAfter (n := 95) 87 (indexFromSlice (0 : Fin ((8 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row087From000Slice0Cell7 : Row087From000Claim (indexAfter (n := 95) 87 (indexFromSlice
    (0 : Fin ((8 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 87) (Row087From000Column (indexAfter
    (n := 95) 87 (indexFromSlice (0 : Fin ((8 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template233
      (Row087From000Witnesses[(indexAfter (n := 95) 87 (indexFromSlice (0 : Fin ((8 + 15) / 16))
        ⟨7, by decide⟩)).val]?.getD [])
      (Row087From000[(indexAfter (n := 95) 87 (indexFromSlice (0 : Fin ((8 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row087From000Slice0 : ∀ j : Fin (indexSliceWidth 8 (0 : Fin ((8 + 15) / 16))),
    Row087From000Claim (indexAfter (n := 95) 87 (indexFromSlice (0 : Fin ((8 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row087From000Slice0Cell0
  · exact Row087From000Slice0Cell1
  · exact Row087From000Slice0Cell2
  · exact Row087From000Slice0Cell3
  · exact Row087From000Slice0Cell4
  · exact Row087From000Slice0Cell5
  · exact Row087From000Slice0Cell6
  · exact Row087From000Slice0Cell7

theorem Row087From000Tail : ∀ j : Fin 8, Row087From000Claim (indexAfter (n := 95) 87 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row087From000Slice0

theorem Row087From000Check : ∀ j : Fin 95, 87 ≤ j.val + 0 → Row087From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 87) Row087From000Tail j hupper


theorem Row087From000OK (j : Fin 95) (hupper : 87 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 87).val] = some F ∧
      decodeFlag root block.flags[(Row087From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row087From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row087From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block324.Rows080From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block324.Rows088From000

open EN.Certificate.ReplayGluingRows.Block324
    EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e



/-- The pattern keys and flag relabelings for row 088 starting at column 000. -/
noncomputable def Row088From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v1525\
    2 v15414;v15185 v15347;v15191 v15353;v15234 v15396;v03077;v03037;v03058"

/-- The serialization and relabeling witnesses for row 088 from column 000. -/
noncomputable def Row088From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v15252\
    /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove32\
    5 v15414/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.ma\
    skMove621;v15185/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0002.maskMove326 v15347/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0004.maskMove622;v15191/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0002.maskMove328 v15353/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0004.maskMove624;v15234/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0002.maskMove328 v15396/EN.Certificate.ReplayGluingRows.Block\
    324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove624;v03077/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove39;v03037/EN.Certificate.ReplayG\
    luingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove38;v03058/EN.Certificate.\
    ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove38"

/-- The block column at an offset from column 000 in row 088. -/
noncomputable def Row088From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 088 from column 000. -/
abbrev Row088From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 88) (Row088From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row088From000Witnesses[j.val]?.getD []) (Row088From000[j.val]?.getD ([], [])).1 = true

theorem Row088From000Slice0Cell0 : Row088From000Claim (indexAfter (n := 95) 88 (indexFromSlice
    (0 : Fin ((7 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 88) (Row088From000Column (indexAfter
    (n := 95) 88 (indexFromSlice (0 : Fin ((7 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template232
      (Row088From000Witnesses[(indexAfter (n := 95) 88 (indexFromSlice (0 : Fin ((7 + 15) / 16))
        ⟨0, by decide⟩)).val]?.getD [])
      (Row088From000[(indexAfter (n := 95) 88 (indexFromSlice (0 : Fin ((7 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row088From000Slice0Cell1 : Row088From000Claim (indexAfter (n := 95) 88 (indexFromSlice
    (0 : Fin ((7 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 88) (Row088From000Column (indexAfter
    (n := 95) 88 (indexFromSlice (0 : Fin ((7 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template232
      (Row088From000Witnesses[(indexAfter (n := 95) 88 (indexFromSlice (0 : Fin ((7 + 15) / 16))
        ⟨1, by decide⟩)).val]?.getD [])
      (Row088From000[(indexAfter (n := 95) 88 (indexFromSlice (0 : Fin ((7 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row088From000Slice0Cell2 : Row088From000Claim (indexAfter (n := 95) 88 (indexFromSlice
    (0 : Fin ((7 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 88) (Row088From000Column (indexAfter
    (n := 95) 88 (indexFromSlice (0 : Fin ((7 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template232
      (Row088From000Witnesses[(indexAfter (n := 95) 88 (indexFromSlice (0 : Fin ((7 + 15) / 16))
        ⟨2, by decide⟩)).val]?.getD [])
      (Row088From000[(indexAfter (n := 95) 88 (indexFromSlice (0 : Fin ((7 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row088From000Slice0Cell3 : Row088From000Claim (indexAfter (n := 95) 88 (indexFromSlice
    (0 : Fin ((7 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 88) (Row088From000Column (indexAfter
    (n := 95) 88 (indexFromSlice (0 : Fin ((7 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template232
      (Row088From000Witnesses[(indexAfter (n := 95) 88 (indexFromSlice (0 : Fin ((7 + 15) / 16))
        ⟨3, by decide⟩)).val]?.getD [])
      (Row088From000[(indexAfter (n := 95) 88 (indexFromSlice (0 : Fin ((7 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row088From000Slice0Cell4 : Row088From000Claim (indexAfter (n := 95) 88 (indexFromSlice
    (0 : Fin ((7 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 88) (Row088From000Column (indexAfter
    (n := 95) 88 (indexFromSlice (0 : Fin ((7 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template233
      (Row088From000Witnesses[(indexAfter (n := 95) 88 (indexFromSlice (0 : Fin ((7 + 15) / 16))
        ⟨4, by decide⟩)).val]?.getD [])
      (Row088From000[(indexAfter (n := 95) 88 (indexFromSlice (0 : Fin ((7 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row088From000Slice0Cell5 : Row088From000Claim (indexAfter (n := 95) 88 (indexFromSlice
    (0 : Fin ((7 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 88) (Row088From000Column (indexAfter
    (n := 95) 88 (indexFromSlice (0 : Fin ((7 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template233
      (Row088From000Witnesses[(indexAfter (n := 95) 88 (indexFromSlice (0 : Fin ((7 + 15) / 16))
        ⟨5, by decide⟩)).val]?.getD [])
      (Row088From000[(indexAfter (n := 95) 88 (indexFromSlice (0 : Fin ((7 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row088From000Slice0Cell6 : Row088From000Claim (indexAfter (n := 95) 88 (indexFromSlice
    (0 : Fin ((7 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 88) (Row088From000Column (indexAfter
    (n := 95) 88 (indexFromSlice (0 : Fin ((7 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template233
      (Row088From000Witnesses[(indexAfter (n := 95) 88 (indexFromSlice (0 : Fin ((7 + 15) / 16))
        ⟨6, by decide⟩)).val]?.getD [])
      (Row088From000[(indexAfter (n := 95) 88 (indexFromSlice (0 : Fin ((7 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row088From000Slice0 : ∀ j : Fin (indexSliceWidth 7 (0 : Fin ((7 + 15) / 16))),
    Row088From000Claim (indexAfter (n := 95) 88 (indexFromSlice (0 : Fin ((7 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row088From000Slice0Cell0
  · exact Row088From000Slice0Cell1
  · exact Row088From000Slice0Cell2
  · exact Row088From000Slice0Cell3
  · exact Row088From000Slice0Cell4
  · exact Row088From000Slice0Cell5
  · exact Row088From000Slice0Cell6

theorem Row088From000Tail : ∀ j : Fin 7, Row088From000Claim (indexAfter (n := 95) 88 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row088From000Slice0

theorem Row088From000Check : ∀ j : Fin 95, 88 ≤ j.val + 0 → Row088From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 88) Row088From000Tail j hupper


theorem Row088From000OK (j : Fin 95) (hupper : 88 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 88).val] = some F ∧
      decodeFlag root block.flags[(Row088From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row088From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row088From000Check j hupper)



/-- The pattern keys and flag relabelings for row 089 starting at column 000. -/
noncomputable def Row089From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v1515\
    4 v15316;v15159 v15321;v15171 v15333;v02906;v02864;v02885"

/-- The serialization and relabeling witnesses for row 089 from column 000. -/
noncomputable def Row089From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v1515\
    4/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove3\
    25 v15316/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.m\
    askMove621;v15159/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Pa\
    rt0002.maskMove328 v15321/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mask\
    Moves.Part0004.maskMove624;v15171/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806\
    c6e.MaskMoves.Part0002.maskMove325 v15333/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc\
    2abe0806c6e.MaskMoves.Part0004.maskMove621;v02906/EN.Certificate.ReplayGluingRows.Block324.Sha\
    redRowsc2abe0806c6e.MaskMoves.Part0000.maskMove38;v02864/EN.Certificate.ReplayGluingRows.Block\
    324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove38;v02885/EN.Certificate.ReplayGluingRow\
    s.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove38"

/-- The block column at an offset from column 000 in row 089. -/
noncomputable def Row089From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 089 from column 000. -/
abbrev Row089From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 89) (Row089From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row089From000Witnesses[j.val]?.getD []) (Row089From000[j.val]?.getD ([], [])).1 = true

theorem Row089From000Slice0Cell0 : Row089From000Claim (indexAfter (n := 95) 89 (indexFromSlice
    (0 : Fin ((6 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 89) (Row089From000Column (indexAfter
    (n := 95) 89 (indexFromSlice (0 : Fin ((6 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template232
      (Row089From000Witnesses[(indexAfter (n := 95) 89 (indexFromSlice (0 : Fin ((6 + 15) / 16))
        ⟨0, by decide⟩)).val]?.getD [])
      (Row089From000[(indexAfter (n := 95) 89 (indexFromSlice (0 : Fin ((6 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row089From000Slice0Cell1 : Row089From000Claim (indexAfter (n := 95) 89 (indexFromSlice
    (0 : Fin ((6 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 89) (Row089From000Column (indexAfter
    (n := 95) 89 (indexFromSlice (0 : Fin ((6 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template232
      (Row089From000Witnesses[(indexAfter (n := 95) 89 (indexFromSlice (0 : Fin ((6 + 15) / 16))
        ⟨1, by decide⟩)).val]?.getD [])
      (Row089From000[(indexAfter (n := 95) 89 (indexFromSlice (0 : Fin ((6 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row089From000Slice0Cell2 : Row089From000Claim (indexAfter (n := 95) 89 (indexFromSlice
    (0 : Fin ((6 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 89) (Row089From000Column (indexAfter
    (n := 95) 89 (indexFromSlice (0 : Fin ((6 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template232
      (Row089From000Witnesses[(indexAfter (n := 95) 89 (indexFromSlice (0 : Fin ((6 + 15) / 16))
        ⟨2, by decide⟩)).val]?.getD [])
      (Row089From000[(indexAfter (n := 95) 89 (indexFromSlice (0 : Fin ((6 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row089From000Slice0Cell3 : Row089From000Claim (indexAfter (n := 95) 89 (indexFromSlice
    (0 : Fin ((6 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 89) (Row089From000Column (indexAfter
    (n := 95) 89 (indexFromSlice (0 : Fin ((6 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template233
      (Row089From000Witnesses[(indexAfter (n := 95) 89 (indexFromSlice (0 : Fin ((6 + 15) / 16))
        ⟨3, by decide⟩)).val]?.getD [])
      (Row089From000[(indexAfter (n := 95) 89 (indexFromSlice (0 : Fin ((6 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row089From000Slice0Cell4 : Row089From000Claim (indexAfter (n := 95) 89 (indexFromSlice
    (0 : Fin ((6 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 89) (Row089From000Column (indexAfter
    (n := 95) 89 (indexFromSlice (0 : Fin ((6 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template233
      (Row089From000Witnesses[(indexAfter (n := 95) 89 (indexFromSlice (0 : Fin ((6 + 15) / 16))
        ⟨4, by decide⟩)).val]?.getD [])
      (Row089From000[(indexAfter (n := 95) 89 (indexFromSlice (0 : Fin ((6 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row089From000Slice0Cell5 : Row089From000Claim (indexAfter (n := 95) 89 (indexFromSlice
    (0 : Fin ((6 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 89) (Row089From000Column (indexAfter
    (n := 95) 89 (indexFromSlice (0 : Fin ((6 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template233
      (Row089From000Witnesses[(indexAfter (n := 95) 89 (indexFromSlice (0 : Fin ((6 + 15) / 16))
        ⟨5, by decide⟩)).val]?.getD [])
      (Row089From000[(indexAfter (n := 95) 89 (indexFromSlice (0 : Fin ((6 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row089From000Slice0 : ∀ j : Fin (indexSliceWidth 6 (0 : Fin ((6 + 15) / 16))),
    Row089From000Claim (indexAfter (n := 95) 89 (indexFromSlice (0 : Fin ((6 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row089From000Slice0Cell0
  · exact Row089From000Slice0Cell1
  · exact Row089From000Slice0Cell2
  · exact Row089From000Slice0Cell3
  · exact Row089From000Slice0Cell4
  · exact Row089From000Slice0Cell5

theorem Row089From000Tail : ∀ j : Fin 6, Row089From000Claim (indexAfter (n := 95) 89 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row089From000Slice0

theorem Row089From000Check : ∀ j : Fin 95, 89 ≤ j.val + 0 → Row089From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 89) Row089From000Tail j hupper


theorem Row089From000OK (j : Fin 95) (hupper : 89 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 89).val] = some F ∧
      decodeFlag root block.flags[(Row089From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row089From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row089From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block324.Rows088From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block324.Rows088From000

open EN.Certificate.ReplayGluingRows.Block324
    EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e



/-- The pattern keys and flag relabelings for row 090 starting at column 000. -/
noncomputable def Row090From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v151\
    53 v15315;v15163 v15325;v02883;v02862;v02904"

/-- The serialization and relabeling witnesses for row 090 from column 000. -/
noncomputable def Row090From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v151\
    53/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove\
    327 v15315/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.\
    maskMove623;v15163/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0002.maskMove327 v15325/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
    kMoves.Part0004.maskMove623;v02883/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
    6c6e.MaskMoves.Part0000.maskMove39;v02862/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc\
    2abe0806c6e.MaskMoves.Part0000.maskMove39;v02904/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0000.maskMove39"

/-- The block column at an offset from column 000 in row 090. -/
noncomputable def Row090From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 090 from column 000. -/
abbrev Row090From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 90) (Row090From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row090From000Witnesses[j.val]?.getD []) (Row090From000[j.val]?.getD ([], [])).1 = true

theorem Row090From000Slice0Cell0 : Row090From000Claim (indexAfter (n := 95) 90 (indexFromSlice
    (0 : Fin ((5 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 90) (Row090From000Column (indexAfter
    (n := 95) 90 (indexFromSlice (0 : Fin ((5 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template232
      (Row090From000Witnesses[(indexAfter (n := 95) 90 (indexFromSlice (0 : Fin ((5 + 15) / 16))
        ⟨0, by decide⟩)).val]?.getD [])
      (Row090From000[(indexAfter (n := 95) 90 (indexFromSlice (0 : Fin ((5 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row090From000Slice0Cell1 : Row090From000Claim (indexAfter (n := 95) 90 (indexFromSlice
    (0 : Fin ((5 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 90) (Row090From000Column (indexAfter
    (n := 95) 90 (indexFromSlice (0 : Fin ((5 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template232
      (Row090From000Witnesses[(indexAfter (n := 95) 90 (indexFromSlice (0 : Fin ((5 + 15) / 16))
        ⟨1, by decide⟩)).val]?.getD [])
      (Row090From000[(indexAfter (n := 95) 90 (indexFromSlice (0 : Fin ((5 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row090From000Slice0Cell2 : Row090From000Claim (indexAfter (n := 95) 90 (indexFromSlice
    (0 : Fin ((5 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 90) (Row090From000Column (indexAfter
    (n := 95) 90 (indexFromSlice (0 : Fin ((5 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template233
      (Row090From000Witnesses[(indexAfter (n := 95) 90 (indexFromSlice (0 : Fin ((5 + 15) / 16))
        ⟨2, by decide⟩)).val]?.getD [])
      (Row090From000[(indexAfter (n := 95) 90 (indexFromSlice (0 : Fin ((5 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row090From000Slice0Cell3 : Row090From000Claim (indexAfter (n := 95) 90 (indexFromSlice
    (0 : Fin ((5 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 90) (Row090From000Column (indexAfter
    (n := 95) 90 (indexFromSlice (0 : Fin ((5 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template233
      (Row090From000Witnesses[(indexAfter (n := 95) 90 (indexFromSlice (0 : Fin ((5 + 15) / 16))
        ⟨3, by decide⟩)).val]?.getD [])
      (Row090From000[(indexAfter (n := 95) 90 (indexFromSlice (0 : Fin ((5 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row090From000Slice0Cell4 : Row090From000Claim (indexAfter (n := 95) 90 (indexFromSlice
    (0 : Fin ((5 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 90) (Row090From000Column (indexAfter
    (n := 95) 90 (indexFromSlice (0 : Fin ((5 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template233
      (Row090From000Witnesses[(indexAfter (n := 95) 90 (indexFromSlice (0 : Fin ((5 + 15) / 16))
        ⟨4, by decide⟩)).val]?.getD [])
      (Row090From000[(indexAfter (n := 95) 90 (indexFromSlice (0 : Fin ((5 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row090From000Slice0 : ∀ j : Fin (indexSliceWidth 5 (0 : Fin ((5 + 15) / 16))),
    Row090From000Claim (indexAfter (n := 95) 90 (indexFromSlice (0 : Fin ((5 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row090From000Slice0Cell0
  · exact Row090From000Slice0Cell1
  · exact Row090From000Slice0Cell2
  · exact Row090From000Slice0Cell3
  · exact Row090From000Slice0Cell4

theorem Row090From000Tail : ∀ j : Fin 5, Row090From000Claim (indexAfter (n := 95) 90 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row090From000Slice0

theorem Row090From000Check : ∀ j : Fin 95, 90 ≤ j.val + 0 → Row090From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 90) Row090From000Tail j hupper


theorem Row090From000OK (j : Fin 95) (hupper : 90 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 90).val] = some F ∧
      decodeFlag root block.flags[(Row090From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row090From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row090From000Check j hupper)



/-- The pattern keys and flag relabelings for row 091 starting at column 000. -/
noncomputable def Row091From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v15\
    210 v15372;v02980;v02959;v03001"

/-- The serialization and relabeling witnesses for row 091 from column 000. -/
noncomputable def Row091From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v15\
    210/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMov\
    e327 v15372/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004\
    .maskMove623;v02980/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.\
    Part0000.maskMove39;v02959/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
    kMoves.Part0000.maskMove39;v03001/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806\
    c6e.MaskMoves.Part0000.maskMove39"

/-- The block column at an offset from column 000 in row 091. -/
noncomputable def Row091From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 091 from column 000. -/
abbrev Row091From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 91) (Row091From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row091From000Witnesses[j.val]?.getD []) (Row091From000[j.val]?.getD ([], [])).1 = true

theorem Row091From000Slice0Cell0 : Row091From000Claim (indexAfter (n := 95) 91 (indexFromSlice
    (0 : Fin ((4 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 91) (Row091From000Column (indexAfter
    (n := 95) 91 (indexFromSlice (0 : Fin ((4 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template232
      (Row091From000Witnesses[(indexAfter (n := 95) 91 (indexFromSlice (0 : Fin ((4 + 15) / 16))
        ⟨0, by decide⟩)).val]?.getD [])
      (Row091From000[(indexAfter (n := 95) 91 (indexFromSlice (0 : Fin ((4 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row091From000Slice0Cell1 : Row091From000Claim (indexAfter (n := 95) 91 (indexFromSlice
    (0 : Fin ((4 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 91) (Row091From000Column (indexAfter
    (n := 95) 91 (indexFromSlice (0 : Fin ((4 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template233
      (Row091From000Witnesses[(indexAfter (n := 95) 91 (indexFromSlice (0 : Fin ((4 + 15) / 16))
        ⟨1, by decide⟩)).val]?.getD [])
      (Row091From000[(indexAfter (n := 95) 91 (indexFromSlice (0 : Fin ((4 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row091From000Slice0Cell2 : Row091From000Claim (indexAfter (n := 95) 91 (indexFromSlice
    (0 : Fin ((4 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 91) (Row091From000Column (indexAfter
    (n := 95) 91 (indexFromSlice (0 : Fin ((4 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template233
      (Row091From000Witnesses[(indexAfter (n := 95) 91 (indexFromSlice (0 : Fin ((4 + 15) / 16))
        ⟨2, by decide⟩)).val]?.getD [])
      (Row091From000[(indexAfter (n := 95) 91 (indexFromSlice (0 : Fin ((4 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row091From000Slice0Cell3 : Row091From000Claim (indexAfter (n := 95) 91 (indexFromSlice
    (0 : Fin ((4 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 91) (Row091From000Column (indexAfter
    (n := 95) 91 (indexFromSlice (0 : Fin ((4 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template233
      (Row091From000Witnesses[(indexAfter (n := 95) 91 (indexFromSlice (0 : Fin ((4 + 15) / 16))
        ⟨3, by decide⟩)).val]?.getD [])
      (Row091From000[(indexAfter (n := 95) 91 (indexFromSlice (0 : Fin ((4 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row091From000Slice0 : ∀ j : Fin (indexSliceWidth 4 (0 : Fin ((4 + 15) / 16))),
    Row091From000Claim (indexAfter (n := 95) 91 (indexFromSlice (0 : Fin ((4 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row091From000Slice0Cell0
  · exact Row091From000Slice0Cell1
  · exact Row091From000Slice0Cell2
  · exact Row091From000Slice0Cell3

theorem Row091From000Tail : ∀ j : Fin 4, Row091From000Claim (indexAfter (n := 95) 91 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row091From000Slice0

theorem Row091From000Check : ∀ j : Fin 95, 91 ≤ j.val + 0 → Row091From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 91) Row091From000Tail j hupper


theorem Row091From000OK (j : Fin 95) (hupper : 91 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 91).val] = some F ∧
      decodeFlag root block.flags[(Row091From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row091From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row091From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block324.Rows088From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block324.Rows088From000

open EN.Certificate.ReplayGluingRows.Block324
    EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e



/-- The pattern keys and flag relabelings for row 092 starting at column 000. -/
noncomputable def Row092From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v0\
    0216;v00181;v00251"

/-- The serialization and relabeling witnesses for row 092 from column 000. -/
noncomputable def Row092From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v0\
    0216/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMo\
    ve1;v00181/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.\
    maskMove1;v00251/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0000.maskMove1"

/-- The block column at an offset from column 000 in row 092. -/
noncomputable def Row092From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 092 from column 000. -/
abbrev Row092From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 92) (Row092From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row092From000Witnesses[j.val]?.getD []) (Row092From000[j.val]?.getD ([], [])).1 = true

theorem Row092From000Slice0Cell0 : Row092From000Claim (indexAfter (n := 95) 92 (indexFromSlice
    (0 : Fin ((3 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 92) (Row092From000Column (indexAfter
    (n := 95) 92 (indexFromSlice (0 : Fin ((3 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template234
      (Row092From000Witnesses[(indexAfter (n := 95) 92 (indexFromSlice (0 : Fin ((3 + 15) / 16))
        ⟨0, by decide⟩)).val]?.getD [])
      (Row092From000[(indexAfter (n := 95) 92 (indexFromSlice (0 : Fin ((3 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row092From000Slice0Cell1 : Row092From000Claim (indexAfter (n := 95) 92 (indexFromSlice
    (0 : Fin ((3 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 92) (Row092From000Column (indexAfter
    (n := 95) 92 (indexFromSlice (0 : Fin ((3 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template234
      (Row092From000Witnesses[(indexAfter (n := 95) 92 (indexFromSlice (0 : Fin ((3 + 15) / 16))
        ⟨1, by decide⟩)).val]?.getD [])
      (Row092From000[(indexAfter (n := 95) 92 (indexFromSlice (0 : Fin ((3 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row092From000Slice0Cell2 : Row092From000Claim (indexAfter (n := 95) 92 (indexFromSlice
    (0 : Fin ((3 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 92) (Row092From000Column (indexAfter
    (n := 95) 92 (indexFromSlice (0 : Fin ((3 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template234
      (Row092From000Witnesses[(indexAfter (n := 95) 92 (indexFromSlice (0 : Fin ((3 + 15) / 16))
        ⟨2, by decide⟩)).val]?.getD [])
      (Row092From000[(indexAfter (n := 95) 92 (indexFromSlice (0 : Fin ((3 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row092From000Slice0 : ∀ j : Fin (indexSliceWidth 3 (0 : Fin ((3 + 15) / 16))),
    Row092From000Claim (indexAfter (n := 95) 92 (indexFromSlice (0 : Fin ((3 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row092From000Slice0Cell0
  · exact Row092From000Slice0Cell1
  · exact Row092From000Slice0Cell2

theorem Row092From000Tail : ∀ j : Fin 3, Row092From000Claim (indexAfter (n := 95) 92 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row092From000Slice0

theorem Row092From000Check : ∀ j : Fin 95, 92 ≤ j.val + 0 → Row092From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 92) Row092From000Tail j hupper


theorem Row092From000OK (j : Fin 95) (hupper : 92 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 92).val] = some F ∧
      decodeFlag root block.flags[(Row092From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row092From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row092From000Check j hupper)



/-- The pattern keys and flag relabelings for row 093 starting at column 000. -/
noncomputable def Row093From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v\
    00162;v00184"

/-- The serialization and relabeling witnesses for row 093 from column 000. -/
noncomputable def Row093From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v\
    00162/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskM\
    ove1;v00184/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000\
    .maskMove0"

/-- The block column at an offset from column 000 in row 093. -/
noncomputable def Row093From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 093 from column 000. -/
abbrev Row093From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 93) (Row093From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row093From000Witnesses[j.val]?.getD []) (Row093From000[j.val]?.getD ([], [])).1 = true

theorem Row093From000Slice0Cell0 : Row093From000Claim (indexAfter (n := 95) 93 (indexFromSlice
    (0 : Fin ((2 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 93) (Row093From000Column (indexAfter
    (n := 95) 93 (indexFromSlice (0 : Fin ((2 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template234
      (Row093From000Witnesses[(indexAfter (n := 95) 93 (indexFromSlice (0 : Fin ((2 + 15) / 16))
        ⟨0, by decide⟩)).val]?.getD [])
      (Row093From000[(indexAfter (n := 95) 93 (indexFromSlice (0 : Fin ((2 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row093From000Slice0Cell1 : Row093From000Claim (indexAfter (n := 95) 93 (indexFromSlice
    (0 : Fin ((2 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 93) (Row093From000Column (indexAfter
    (n := 95) 93 (indexFromSlice (0 : Fin ((2 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template234
      (Row093From000Witnesses[(indexAfter (n := 95) 93 (indexFromSlice (0 : Fin ((2 + 15) / 16))
        ⟨1, by decide⟩)).val]?.getD [])
      (Row093From000[(indexAfter (n := 95) 93 (indexFromSlice (0 : Fin ((2 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row093From000Slice0 : ∀ j : Fin (indexSliceWidth 2 (0 : Fin ((2 + 15) / 16))),
    Row093From000Claim (indexAfter (n := 95) 93 (indexFromSlice (0 : Fin ((2 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row093From000Slice0Cell0
  · exact Row093From000Slice0Cell1

theorem Row093From000Tail : ∀ j : Fin 2, Row093From000Claim (indexAfter (n := 95) 93 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row093From000Slice0

theorem Row093From000Check : ∀ j : Fin 95, 93 ≤ j.val + 0 → Row093From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 93) Row093From000Tail j hupper


theorem Row093From000OK (j : Fin 95) (hupper : 93 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 93).val] = some F ∧
      decodeFlag root block.flags[(Row093From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row093From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row093From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block324.Rows088From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block324.Rows088From000

open EN.Certificate.ReplayGluingRows.Block324
    EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e



/-- The pattern keys and flag relabelings for row 094 starting at column 000. -/
noncomputable def Row094From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;\
    v00219"

/-- The serialization and relabeling witnesses for row 094 from column 000. -/
noncomputable def Row094From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;\
    v00219/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.mask\
    Move0"

/-- The block column at an offset from column 000 in row 094. -/
noncomputable def Row094From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 094 from column 000. -/
abbrev Row094From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 94) (Row094From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row094From000Witnesses[j.val]?.getD []) (Row094From000[j.val]?.getD ([], [])).1 = true

theorem Row094From000Slice0Cell0 : Row094From000Claim (indexAfter (n := 95) 94 (indexFromSlice
    (0 : Fin ((1 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 94) (Row094From000Column (indexAfter
    (n := 95) 94 (indexFromSlice (0 : Fin ((1 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0007.template234
      (Row094From000Witnesses[(indexAfter (n := 95) 94 (indexFromSlice (0 : Fin ((1 + 15) / 16))
        ⟨0, by decide⟩)).val]?.getD [])
      (Row094From000[(indexAfter (n := 95) 94 (indexFromSlice (0 : Fin ((1 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row094From000Slice0 : ∀ j : Fin (indexSliceWidth 1 (0 : Fin ((1 + 15) / 16))),
    Row094From000Claim (indexAfter (n := 95) 94 (indexFromSlice (0 : Fin ((1 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row094From000Slice0Cell0

theorem Row094From000Tail : ∀ j : Fin 1, Row094From000Claim (indexAfter (n := 95) 94 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row094From000Slice0

theorem Row094From000Check : ∀ j : Fin 95, 94 ≤ j.val + 0 → Row094From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 94) Row094From000Tail j hupper


theorem Row094From000OK (j : Fin 95) (hupper : 94 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 94).val] = some F ∧
      decodeFlag root block.flags[(Row094From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row094From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row094From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block324.Rows088From000
end
end
end
