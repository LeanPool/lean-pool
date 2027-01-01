/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.RowLiteral
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block089.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Targets
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingTemplateBridge
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P026
public import LeanPool.ErdosNesetril.Replay.Keys.P027
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Replay.Keys.P066
public import LeanPool.ErdosNesetril.Replay.Keys.P067
public import LeanPool.ErdosNesetril.Replay.Keys.P068
public import LeanPool.ErdosNesetril.Replay.Keys.P072
public import LeanPool.ErdosNesetril.Replay.Keys.P073
public import LeanPool.ErdosNesetril.Replay.Keys.P075
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block081Matrix
public import LeanPool.ErdosNesetril.Replay.Batches.GluingBlock090.B0001
public import LeanPool.ErdosNesetril.Replay.Batches.GluingBlock090.B0002

/-! Check gluing witnesses and assemble the verified table for block 090. -/

@[expose] public section

/- ENReplay.Batches.GluingBlock090.B0000 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block090.Rows000From000

open EN.Certificate.ReplayGluingRows.Block090
    EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 000 starting at column 000. -/
noncomputable def Row000From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    "v01430 v02260;v01388 v02181;v01351 v02128;v02526 v02738;v02539 v02751;v02539 v02675;v02696 v03\
    000;v02751 v03076;v02607 v02903;v02751 v02979;v07601 v10380 v12753 v13611;v07581 v10326 v1276\
    6 v13578;v07612 v10340 v12785 v13545;v07616 v10392 v12773 v13585;v02706 v03010;v05658 v06627 v\
    09720 v10271;v02766 v03080;v05609 v06543 v09678 v10259;v02614 v02913;v05532 v06452 v09652 v102\
    40;v05637 v06578 v09692 v10264;v02761 v02985;v05672 v06641 v09725 v10264;v07281 v10037 v12440 \
    v12717;v07233 v09967 v12365 v12724;v07233 v09841 v12365 v12632;v07263 v09932 v12401 v12696;v07\
    286 v10016 v12417 v12728;v07828 v10642 v12972 v13755;v07848 v10712 v13011 v13814;v07768 v1060\
    7 v12947 v13781;v07736 v10460 v12861 v13649;v07808 v10565 v12915 v13748;v07854 v10691 v12991 v\
    13788"

/-- The serialization and relabeling witnesses for row 000 from column 000. -/
noncomputable def Row000From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    "v01430/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
      .maskMove0 v02260/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMo\
      ves.Part0000.maskMove19;v01388/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0000.maskMove0 v02181/EN.Certificate.ReplayGluingRows.Block090.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove19;v01351/EN.Certificate.ReplayGluingRows.\
      Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove1 v02128/EN.Certificate.Repla\
      yGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove20;v02526/EN.Cert\
      ificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove3 v0\
      2738/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
      maskMove22;v02539/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMo\
      ves.Part0000.maskMove3 v02751/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa\
      4c1b7.MaskMoves.Part0000.maskMove22;v02539/EN.Certificate.ReplayGluingRows.Block090.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove7 v02675/EN.Certificate.ReplayGluingRows.B\
      lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove21;v02696/EN.Certificate.Repla\
      yGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove10 v03000/EN.Cert\
      ificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove23;v\
      02751/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
      .maskMove9 v03076/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMo\
      ves.Part0000.maskMove23;v02607/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0000.maskMove9 v02903/EN.Certificate.ReplayGluingRows.Block090.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove23;v02751/EN.Certificate.ReplayGluingRows.\
      Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove10 v02979/EN.Certificate.Repl\
      ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove24;v07601/EN.Cer\
      tificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove33 \
      v10380/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      0.maskMove63 v12753/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mask\
      Moves.Part0000.maskMove86 v13611/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0000.maskMove122;v07581/EN.Certificate.ReplayGluingRows.Block090.\
      SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove35 v10326/EN.Certificate.ReplayGluingR\
      ows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove63 v12766/EN.Certificate.\
      ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove86 v13578/EN\
      .Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
      e122;v07612/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Pa\
      rt0000.maskMove33 v10340/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0000.maskMove64 v12785/EN.Certificate.ReplayGluingRows.Block090.SharedRow\
      sb657caa4c1b7.MaskMoves.Part0000.maskMove86 v13545/EN.Certificate.ReplayGluingRows.Block\
      090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove122;v07616/EN.Certificate.ReplayGl\
      uingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove33 v10392/EN.Certifi\
      cate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove63 v127\
      73/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
      skMove86 v13585/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMove\
      s.Part0000.maskMove123;v02706/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa\
      4c1b7.MaskMoves.Part0000.maskMove10 v03010/EN.Certificate.ReplayGluingRows.Block090.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove23;v05658/EN.Certificate.ReplayGluingRows.\
      Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove37 v06627/EN.Certificate.Repl\
      ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove65 v09720/EN.Cer\
      tificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove91 \
      v10271/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      0.maskMove127;v02766/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
      kMoves.Part0000.maskMove9 v03080/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0000.maskMove24;v05609/EN.Certificate.ReplayGluingRows.Block090.S\
      haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove37 v06543/EN.Certificate.ReplayGluingRo\
      ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove65 v09678/EN.Certificate.R\
      eplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove90 v10259/EN.\
      Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
      126;v02614/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0000.maskMove10 v02913/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.\
      MaskMoves.Part0000.maskMove23;v05532/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
      b657caa4c1b7.MaskMoves.Part0000.maskMove37 v06452/EN.Certificate.ReplayGluingRows.Block0\
      90.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove65 v09652/EN.Certificate.ReplayGlui\
      ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove91 v10240/EN.Certifica\
      te.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove125;v0563\
      7/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mas\
      kMove37 v06578/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0000.maskMove65 v09692/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c\
      1b7.MaskMoves.Part0000.maskMove91 v10264/EN.Certificate.ReplayGluingRows.Block090.Shared\
      Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove126;v02761/EN.Certificate.ReplayGluingRows.B\
      lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove10 v02985/EN.Certificate.Repla\
      yGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove24;v05672/EN.Cert\
      ificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove37 v\
      06641/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
      .maskMove65 v09725/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
      oves.Part0000.maskMove90 v10264/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657c\
      aa4c1b7.MaskMoves.Part0001.maskMove128;v07281/EN.Certificate.ReplayGluingRows.Block090.S\
      haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove38 v10037/EN.Certificate.ReplayGluingRo\
      ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove66 v12440/EN.Certificate.R\
      eplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove92 v12717/EN.\
      Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
      130;v07233/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0000.maskMove38 v09967/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.\
      MaskMoves.Part0000.maskMove66 v12365/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
      b657caa4c1b7.MaskMoves.Part0000.maskMove92 v12724/EN.Certificate.ReplayGluingRows.Block0\
      90.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove129;v07233/EN.Certificate.ReplayGlu\
      ingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove40 v09841/EN.Certific\
      ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove66 v1236\
      5/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mas\
      kMove94 v12632/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0001.maskMove129;v07263/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0000.maskMove39 v09932/EN.Certificate.ReplayGluingRows.Block090.Share\
      dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove66 v12401/EN.Certificate.ReplayGluingRows.B\
      lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove93 v12696/EN.Certificate.Repla\
      yGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove129;v07286/EN.Cer\
      tificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove38 \
      v10016/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      0.maskMove66 v12417/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mask\
      Moves.Part0000.maskMove92 v12728/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0001.maskMove130;v07828/EN.Certificate.ReplayGluingRows.Block090.\
      SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove41 v10642/EN.Certificate.ReplayGluingR\
      ows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove67 v12972/EN.Certificate.\
      ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove95 v13755/EN\
      .Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMov\
      e132;v07848/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Pa\
      rt0000.maskMove41 v10712/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0000.maskMove67 v13011/EN.Certificate.ReplayGluingRows.Block090.SharedRow\
      sb657caa4c1b7.MaskMoves.Part0000.maskMove95 v13814/EN.Certificate.ReplayGluingRows.Block\
      090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove131;v07768/EN.Certificate.ReplayGl\
      uingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove41 v10607/EN.Certifi\
      cate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove67 v129\
      47/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
      skMove95 v13781/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMove\
      s.Part0001.maskMove131;v07736/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa\
      4c1b7.MaskMoves.Part0000.maskMove41 v10460/EN.Certificate.ReplayGluingRows.Block090.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove67 v12861/EN.Certificate.ReplayGluingRows.\
      Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove95 v13649/EN.Certificate.Repl\
      ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove131;v07808/EN.Ce\
      rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove4\
      2 v10565/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      000.maskMove67 v12915/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Ma\
      skMoves.Part0000.maskMove96 v13748/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0001.maskMove131;v07854/EN.Certificate.ReplayGluingRows.Block09\
      0.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove41 v10691/EN.Certificate.ReplayGluin\
      gRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove67 v12991/EN.Certificat\
      e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove95 v13788/\
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
      ove132"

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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template0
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template0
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template0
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
    ";v01372 v02149;v01309 v02065;v02539 v02751;v02513 v02772;v02526 v02696;v02675 v02979;v027\
      17 v03055;v02586 v02882;v02738 v03000;v07581 v10333 v12766 v13592;v07564 v10307 v12796 v\
      13566;v07570 v10314 v12759 v13526;v07588 v10347 v12806 v13573;v02685 v02989;v05595 v0652\
      9 v09692 v10264;v02732 v03065;v05581 v06508 v09666 v10247;v02601 v02892;v05504 v06417 v0\
      9631 v10233;v05588 v06515 v09673 v10254;v02745 v03006;v05602 v06536 v09699 v10271;v0723\
      3 v09974 v12365 v12728;v07215 v09946 v12335 v12710;v07221 v09820 v12348 v12607;v07226 v0\
      9911 v12341 v12678;v07240 v09960 v12353 v12717;v07762 v10586 v12935 v13741;v07768 v1061\
      4 v12947 v13795;v07749 v10579 v12929 v13769;v07717 v10432 v12843 v13642;v07755 v10537 v1\
      2887 v13729;v07775 v10600 v12941 v13776"

/-- The serialization and relabeling witnesses for row 001 from column 000. -/
noncomputable def Row001From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";v01372/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mas\
    kMove0 v02149/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove19;v01309/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove1 v02065/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove20;v02539/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove2 v02751/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove21;v02513/EN.Certificate.ReplayGluingRows.Block090.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove5 v02772/EN.Certificate.ReplayGluingRows.Block090.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove22;v02526/EN.Certificate.ReplayGluingRows.Bl\
    ock090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove5 v02696/EN.Certificate.ReplayGluingR\
    ows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove21;v02675/EN.Certificate.Replay\
    GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove10 v02979/EN.Certificate\
    .ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove23;v02717/EN.Cert\
    ificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove9 v03055/E\
    N.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove23;v\
    02586/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove9 v02882/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove23;v02738/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove9 v03000/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove24;v07581/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove36 v10333/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove63 v12766/EN.Certificate.ReplayGluingRows.Block090.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove87 v13592/EN.Certificate.ReplayGluingRows.Block090.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove122;v07564/EN.Certificate.ReplayGluingRows.B\
    lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove35 v10307/EN.Certificate.ReplayGluin\
    gRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove63 v12796/EN.Certificate.Repl\
    ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove88 v13566/EN.Certifica\
    te.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove122;v07570/EN.C\
    ertificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove36 v103\
    14/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    64 v12759/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove89 v13526/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove122;v07588/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove35 v10347/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove63 v12806/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove88 v13573/EN.Certificate.ReplayGluingRows.Block090.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove123;v02685/EN.Certificate.ReplayGluingRows.Block090\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove10 v02989/EN.Certificate.ReplayGluingRows.B\
    lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove23;v05595/EN.Certificate.ReplayGluin\
    gRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove37 v06529/EN.Certificate.Repl\
    ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove65 v09692/EN.Certifica\
    te.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove90 v10264/EN.Ce\
    rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove127;v027\
    32/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    9 v03065/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove23;v05581/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove37 v06508/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove65 v09666/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove90 v10247/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove124;v02601/EN.Certificate.ReplayGluingRows.Block090.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0000.maskMove9 v02892/EN.Certificate.ReplayGluingRows.Block090.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove23;v05504/EN.Certificate.ReplayGluingRows.Bloc\
    k090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove37 v06417/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove65 v09631/EN.Certificate.ReplayG\
    luingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove91 v10233/EN.Certificate.\
    ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove125;v05588/EN.Cert\
    ificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove37 v06515/\
    EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove65 \
    v09673/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move91 v10254/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove125;v02745/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0000.maskMove10 v03006/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove24;v05602/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove37 v06536/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove65 v09699/EN.Certificate.ReplayGluingRows.Block090.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove90 v10271/EN.Certificate.ReplayGluingRows.Block\
    090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove128;v07233/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove39 v09974/EN.Certificate.ReplayG\
    luingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove66 v12365/EN.Certificate.\
    ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove93 v12728/EN.Certi\
    ficate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove129;v07215/\
    EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove38 \
    v09946/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move66 v12335/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove92 v12710/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove129;v07221/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove38 v09820/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove66 v12348/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove92 v12607/EN.Certificate.ReplayGluingRows.Block090.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove129;v07226/EN.Certificate.ReplayGluingRows.Bloc\
    k090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove39 v09911/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove66 v12341/EN.Certificate.ReplayG\
    luingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove93 v12678/EN.Certificate.\
    ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove129;v07240/EN.Cert\
    ificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove38 v09960/\
    EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove66 \
    v12353/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move92 v12717/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove129;v07762/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0000.maskMove41 v10586/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove67 v12935/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove95 v13741/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove132;v07768/EN.Certificate.ReplayGluingRows.Block090.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove42 v10614/EN.Certificate.ReplayGluingRows.Bloc\
    k090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove67 v12947/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove96 v13795/EN.Certificate.ReplayG\
    luingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove131;v07749/EN.Certificate\
    .ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove41 v10579/EN.Cert\
    ificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove67 v12929/\
    EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove95 \
    v13769/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move131;v07717/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    000.maskMove41 v10432/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0000.maskMove67 v12843/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove95 v13642/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove131;v07755/EN.Certificate.ReplayGluingRows.Block090.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove42 v10537/EN.Certificate.ReplayGluingRows.Block090.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove67 v12887/EN.Certificate.ReplayGluingRows.Bloc\
    k090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove96 v13729/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove131;v07775/EN.Certificate.Replay\
    GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove41 v10600/EN.Certificate\
    .ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove67 v12941/EN.Cert\
    ificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove95 v13776/\
    EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove132"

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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template0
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template0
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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

end EN.Certificate.ReplayGluingRows.Block090.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block090.Rows000From000

open EN.Certificate.ReplayGluingRows.Block090
    EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 002 starting at column 000. -/
noncomputable def Row002From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;v01293 v02049;v02539 v02675;v02526 v02696;v02539 v02662;v02662 v02958;v02641 v03034;v02565 v\
    02861;v02675 v02958;v07612 v10300 v12785 v13512;v07570 v10281 v12759 v13472;v07601 v10281 v127\
    53 v13465;v07616 v10300 v12773 v13491;v02669 v02968;v05560 v06487 v09652 v10240;v02656 v03044;\
    v05546 v06466 v09624 v10226;v02580 v02871;v05497 v06410 v09619 v10221;v05553 v06473 v09631 v10\
    233;v02690 v02964;v05567 v06494 v09659 v10240;v07263 v09897 v12401 v12664;v07226 v09869 v1234\
    1 v12657;v07226 v09806 v12341 v12593;v07252 v09862 v12378 v12650;v07269 v09883 v12383 v12664;v\
    07794 v10495 v12894 v13687;v07808 v10523 v12915 v13715;v07755 v10488 v12887 v13675;v07723 v104\
    18 v12836 v13628;v07788 v10481 v12881 v13668;v07815 v10509 v12901 v13694"

/-- The serialization and relabeling witnesses for row 002 from column 000. -/
noncomputable def Row002From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;v01293/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part00\
      00.maskMove0 v02049/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mask\
      Moves.Part0000.maskMove19;v02539/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0000.maskMove6 v02675/EN.Certificate.ReplayGluingRows.Block090.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove22;v02526/EN.Certificate.ReplayGluingRow\
      s.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove4 v02696/EN.Certificate.Rep\
      layGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove22;v02539/EN.Ce\
      rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove8 \
      v02662/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      0.maskMove22;v02662/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mask\
      Moves.Part0000.maskMove9 v02958/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657c\
      aa4c1b7.MaskMoves.Part0000.maskMove23;v02641/EN.Certificate.ReplayGluingRows.Block090.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove9 v03034/EN.Certificate.ReplayGluingRows\
      .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove23;v02565/EN.Certificate.Rep\
      layGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove9 v02861/EN.Cer\
      tificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove23;\
      v02675/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      0.maskMove9 v02958/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
      oves.Part0000.maskMove24;v07612/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657c\
      aa4c1b7.MaskMoves.Part0000.maskMove34 v10300/EN.Certificate.ReplayGluingRows.Block090.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove63 v12785/EN.Certificate.ReplayGluingRow\
      s.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove87 v13512/EN.Certificate.Re\
      playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove122;v07570/EN.\
      Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
      35 v10281/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part\
      0000.maskMove63 v12759/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
      askMoves.Part0000.maskMove88 v13472/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb\
      657caa4c1b7.MaskMoves.Part0000.maskMove122;v07601/EN.Certificate.ReplayGluingRows.Block0\
      90.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove35 v10281/EN.Certificate.ReplayGlui\
      ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove64 v12753/EN.Certifica\
      te.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove88 v13465\
      /EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
      Move122;v07616/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0000.maskMove35 v10300/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c\
      1b7.MaskMoves.Part0000.maskMove64 v12773/EN.Certificate.ReplayGluingRows.Block090.Shared\
      Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove88 v13491/EN.Certificate.ReplayGluingRows.Bl\
      ock090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove122;v02669/EN.Certificate.Repla\
      yGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove10 v02968/EN.Cert\
      ificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove23;v\
      05560/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
      .maskMove37 v06487/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
      oves.Part0000.maskMove65 v09652/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657c\
      aa4c1b7.MaskMoves.Part0000.maskMove90 v10240/EN.Certificate.ReplayGluingRows.Block090.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove124;v02656/EN.Certificate.ReplayGluingRo\
      ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove9 v03044/EN.Certificate.Re\
      playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove23;v05546/EN.C\
      ertificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove3\
      7 v06466/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      000.maskMove65 v09624/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Ma\
      skMoves.Part0000.maskMove90 v10226/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0000.maskMove124;v02580/EN.Certificate.ReplayGluingRows.Block09\
      0.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove9 v02871/EN.Certificate.ReplayGluing\
      Rows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove23;v05497/EN.Certificate\
      .ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove37 v06410/E\
      N.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
      ve65 v09619/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Pa\
      rt0000.maskMove91 v10221/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0000.maskMove125;v05553/EN.Certificate.ReplayGluingRows.Block090.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0000.maskMove37 v06473/EN.Certificate.ReplayGluingRows.Bloc\
      k090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove65 v09631/EN.Certificate.ReplayGl\
      uingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove90 v10233/EN.Certifi\
      cate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove124;v02\
      690/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
      askMove9 v02964/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMove\
      s.Part0000.maskMove24;v05567/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0000.maskMove37 v06494/EN.Certificate.ReplayGluingRows.Block090.Share\
      dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove65 v09659/EN.Certificate.ReplayGluingRows.B\
      lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove90 v10240/EN.Certificate.Repla\
      yGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove126;v07263/EN.Cer\
      tificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove38 \
      v09897/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      0.maskMove66 v12401/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mask\
      Moves.Part0000.maskMove92 v12664/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0001.maskMove130;v07226/EN.Certificate.ReplayGluingRows.Block090.\
      SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove38 v09869/EN.Certificate.ReplayGluingR\
      ows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove66 v12341/EN.Certificate.\
      ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove92 v12657/EN\
      .Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMov\
      e129;v07226/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Pa\
      rt0000.maskMove40 v09806/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0000.maskMove66 v12341/EN.Certificate.ReplayGluingRows.Block090.SharedRow\
      sb657caa4c1b7.MaskMoves.Part0000.maskMove94 v12593/EN.Certificate.ReplayGluingRows.Block\
      090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove129;v07252/EN.Certificate.ReplayGl\
      uingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove38 v09862/EN.Certifi\
      cate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove66 v123\
      78/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
      skMove92 v12650/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMove\
      s.Part0001.maskMove129;v07269/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa\
      4c1b7.MaskMoves.Part0000.maskMove38 v09883/EN.Certificate.ReplayGluingRows.Block090.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove66 v12383/EN.Certificate.ReplayGluingRows.\
      Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove92 v12664/EN.Certificate.Repl\
      ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove129;v07794/EN.Ce\
      rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove4\
      1 v10495/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      000.maskMove67 v12894/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Ma\
      skMoves.Part0000.maskMove95 v13687/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0001.maskMove131;v07808/EN.Certificate.ReplayGluingRows.Block09\
      0.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove41 v10523/EN.Certificate.ReplayGluin\
      gRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove67 v12915/EN.Certificat\
      e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove95 v13715/\
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
      ove131;v07755/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.\
      Part0000.maskMove41 v10488/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
      b7.MaskMoves.Part0000.maskMove67 v12887/EN.Certificate.ReplayGluingRows.Block090.SharedR\
      owsb657caa4c1b7.MaskMoves.Part0000.maskMove95 v13675/EN.Certificate.ReplayGluingRows.Blo\
      ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove131;v07723/EN.Certificate.Replay\
      GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove41 v10418/EN.Certi\
      ficate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove67 v1\
      2836/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
      maskMove95 v13628/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMo\
      ves.Part0001.maskMove131;v07788/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657c\
      aa4c1b7.MaskMoves.Part0000.maskMove41 v10481/EN.Certificate.ReplayGluingRows.Block090.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove67 v12881/EN.Certificate.ReplayGluingRow\
      s.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove95 v13668/EN.Certificate.Re\
      playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove131;v07815/EN.\
      Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
      41 v10509/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part\
      0000.maskMove67 v12901/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
      askMoves.Part0000.maskMove95 v13694/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb\
      657caa4c1b7.MaskMoves.Part0001.maskMove131"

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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template0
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
    v02903;v07570 v12759 v10359 v13552;v07581 v12766 v10326 v13578;v07616 v12773 v10392 v13585;v07\
    612 v12785 v10340 v13545;v02697 v03001;v08325 v08880 v10347 v10600;v02752 v03077;v08267 v0875\
    4 v10326 v10607;v02752 v02982;v08267 v08705 v10319 v10586;v08291 v08796 v10333 v10614;v02608 v\
    02904;v08308 v08859 v10340 v10593;v09607 v12806 v12573 v12941;v09527 v12766 v12538 v12947;v095\
    86 v12766 v12578 v12947;v09560 v12802 v12559 v12935;v09593 v12812 v12582 v12954;v10281 v13465 \
    v14659 v14794;v10314 v13526 v14654 v14819;v10319 v13533 v14666 v14812;v10326 v13484 v14666 v14\
    752;v10333 v13538 v14670 v14805;v10340 v13545 v14675 v14801"

/-- The serialization and relabeling witnesses for row 003 from column 000. -/
noncomputable def Row003From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;v01430/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove11 v02260/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove25;v01388/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove11 v02181/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove25;v01351/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0000.maskMove12 v02128/EN.Certificate.ReplayGluingRows.Block090.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0000.maskMove26;v02696/EN.Certificate.ReplayGluingRows.Block090.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove14 v03000/EN.Certificate.ReplayGluingRows.Blo\
    ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove27;v02751/EN.Certificate.ReplayGluingR\
    ows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove13 v03076/EN.Certificate.Replay\
    GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove27;v02751/EN.Certificate\
    .ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove14 v02979/EN.Cert\
    ificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove28;v02607/\
    EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove13 \
    v02903/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move27;v07570/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove43 v12759/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove68 v10359/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove97 v13552/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove134;v07581/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove44 v12766/EN.Certificate.ReplayGluingRows.Block090.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove68 v10326/EN.Certificate.ReplayGluingRows.Block\
    090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove97 v13578/EN.Certificate.ReplayGluingRow\
    s.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove133;v07616/EN.Certificate.ReplayG\
    luingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove43 v12773/EN.Certificate.\
    ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove68 v10392/EN.Certi\
    ficate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove97 v13585/E\
    N.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove134;\
    v07612/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move45 v12785/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove68 v10340/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove98 v13545/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove133;v02697/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove14 v03001/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove27;v08325/EN.Certificate.ReplayGluingRows.Block090.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove49 v08880/EN.Certificate.ReplayGluingRows.Block\
    090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove73 v10347/EN.Certificate.ReplayGluingRow\
    s.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove101 v10600/EN.Certificate.ReplayG\
    luingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove141;v02752/EN.Certificate\
    .ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove13 v03077/EN.Cert\
    ificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove27;v08267/\
    EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove48 \
    v08754/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move73 v10326/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove101 v10607/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0001.maskMove141;v02752/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove14 v02982/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove28;v08267/EN.Certificate.ReplayGluingRows.Block090.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove49 v08705/EN.Certificate.ReplayGluingRows.Block090.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove73 v10319/EN.Certificate.ReplayGluingRows.Bloc\
    k090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove101 v10586/EN.Certificate.ReplayGluingR\
    ows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove141;v08291/EN.Certificate.Repla\
    yGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove48 v08796/EN.Certificat\
    e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove73 v10333/EN.Cer\
    tificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove101 v1061\
    4/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove1\
    41;v02608/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove13 v02904/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove27;v08308/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove48 v08859/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove73 v10340/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0000.maskMove101 v10593/EN.Certificate.ReplayGluingRows.Block090.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove141;v09607/EN.Certificate.ReplayGluingRows.Block090\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove51 v12806/EN.Certificate.ReplayGluingRows.B\
    lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove76 v12573/EN.Certificate.ReplayGluin\
    gRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove105 v12941/EN.Certificate.Rep\
    layGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove142;v09527/EN.Certifi\
    cate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove50 v12766/EN.\
    Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove74 v12\
    538/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
    e103 v12947/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001\
    .maskMove142;v09586/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove50 v12766/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove75 v12578/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove103 v12947/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0001.maskMove143;v09560/EN.Certificate.ReplayGluingRows.Block090.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove50 v12802/EN.Certificate.ReplayGluingRows.Block\
    090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove74 v12559/EN.Certificate.ReplayGluingRow\
    s.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove106 v12935/EN.Certificate.ReplayG\
    luingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove142;v09593/EN.Certificate\
    .ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove51 v12812/EN.Cert\
    ificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove76 v12582/\
    EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove10\
    4 v12954/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove142;v10281/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove52 v13465/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove77 v14659/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove107 v14794/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove144;v10314/EN.Certificate.ReplayGluingRows.Block090.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove53 v13526/EN.Certificate.ReplayGluingRows.Block090\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove77 v14654/EN.Certificate.ReplayGluingRows.B\
    lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove107 v14819/EN.Certificate.ReplayGlui\
    ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove144;v10319/EN.Certificate.Re\
    playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove52 v13533/EN.Certifi\
    cate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove77 v14666/EN.\
    Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v1\
    4812/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve144;v10326/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove52 v13484/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove78 v14666/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove111 v14752/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove145;v10333/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove52 v13538/EN.Certificate.ReplayGluingRows.Block090.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove77 v14670/EN.Certificate.ReplayGluingRows.Block\
    090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove107 v14805/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove144;v10340/EN.Certificate.Replay\
    GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove52 v13545/EN.Certificate\
    .ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove77 v14675/EN.Cert\
    ificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove107 v14801\
    /EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove14\
    5"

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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template9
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template9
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template9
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template9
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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

end EN.Certificate.ReplayGluingRows.Block090.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block090.Rows000From000

open EN.Certificate.ReplayGluingRows.Block090
    EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 004 starting at column 000. -/
noncomputable def Row004From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;v01372 v02149;v01309 v02065;v02675 v02979;v02717 v03055;v02738 v03000;v02586 v02882;v\
      07577 v12802 v10319 v13538;v07564 v12796 v10307 v13566;v07588 v12806 v10347 v13573;v0757\
      0 v12759 v10314 v13526;v02676 v02980;v08260 v08740 v10392 v10691;v02718 v03056;v08227 v0\
      8712 v10373 v10705;v02739 v03003;v08234 v08663 v10359 v10642;v08239 v08719 v10380 v10712\
      \x3bv02587 v02883;v08246 v08733 v10387 v10670;v09527 v12773 v12538 v12991;v09508 v12746 \
      v12516 v13004;v09520 v12753 v12528 v13011;v09513 v12759 v12521 v12972;v09520 v12789 v125\
      28 v13017;v10288 v13484 v14670 v14851;v10319 v13538 v14666 v14876;v10354 v13519 v14649 v\
      14869;v10359 v13465 v14654 v14773;v10366 v13526 v14659 v14862;v10359 v13552 v14654 v1481\
      9"

/-- The serialization and relabeling witnesses for row 004 from column 000. -/
noncomputable def Row004From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;v01372/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part\
      0000.maskMove11 v02149/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
      askMoves.Part0000.maskMove25;v01309/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb\
      657caa4c1b7.MaskMoves.Part0000.maskMove12 v02065/EN.Certificate.ReplayGluingRows.Block09\
      0.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove26;v02675/EN.Certificate.ReplayGluin\
      gRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove14 v02979/EN.Certificat\
      e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove27;v02717/\
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
      ove13 v03055/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.P\
      art0000.maskMove27;v02738/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b\
      7.MaskMoves.Part0000.maskMove13 v03000/EN.Certificate.ReplayGluingRows.Block090.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0000.maskMove28;v02586/EN.Certificate.ReplayGluingRows.Bloc\
      k090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove13 v02882/EN.Certificate.ReplayGl\
      uingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove27;v07577/EN.Certifi\
      cate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove44 v128\
      02/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
      skMove68 v10319/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMove\
      s.Part0000.maskMove97 v13538/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0001.maskMove134;v07564/EN.Certificate.ReplayGluingRows.Block090.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove44 v12796/EN.Certificate.ReplayGluingRows.\
      Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove69 v10307/EN.Certificate.Repl\
      ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove97 v13566/EN.Cer\
      tificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove133\
      \x3bv07588/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0000.maskMove44 v12806/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.\
      MaskMoves.Part0000.maskMove69 v10347/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
      b657caa4c1b7.MaskMoves.Part0000.maskMove97 v13573/EN.Certificate.ReplayGluingRows.Block0\
      90.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove133;v07570/EN.Certificate.ReplayGlu\
      ingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove45 v12759/EN.Certific\
      ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove70 v1031\
      4/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mas\
      kMove97 v13526/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0001.maskMove133;v02676/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0000.maskMove14 v02980/EN.Certificate.ReplayGluingRows.Block090.Share\
      dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove27;v08260/EN.Certificate.ReplayGluingRows.B\
      lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove48 v08740/EN.Certificate.Repla\
      yGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove73 v10392/EN.Cert\
      ificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove101 \
      v10691/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      1.maskMove141;v02718/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
      kMoves.Part0000.maskMove13 v03056/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb65\
      7caa4c1b7.MaskMoves.Part0000.maskMove27;v08227/EN.Certificate.ReplayGluingRows.Block090.\
      SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove48 v08712/EN.Certificate.ReplayGluingR\
      ows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove73 v10373/EN.Certificate.\
      ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove101 v10705/E\
      N.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
      ve141;v02739/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.P\
      art0000.maskMove13 v03003/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b\
      7.MaskMoves.Part0000.maskMove28;v08234/EN.Certificate.ReplayGluingRows.Block090.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0000.maskMove48 v08663/EN.Certificate.ReplayGluingRows.Bloc\
      k090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove73 v10359/EN.Certificate.ReplayGl\
      uingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove101 v10642/EN.Certif\
      icate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove141;v0\
      8239/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
      maskMove48 v08719/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMo\
      ves.Part0000.maskMove73 v10380/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0000.maskMove101 v10712/EN.Certificate.ReplayGluingRows.Block090.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove141;v02587/EN.Certificate.ReplayGluingRo\
      ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove13 v02883/EN.Certificate.R\
      eplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove27;v08246/EN.\
      Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
      48 v08733/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part\
      0000.maskMove73 v10387/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
      askMoves.Part0000.maskMove102 v10670/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
      b657caa4c1b7.MaskMoves.Part0001.maskMove141;v09527/EN.Certificate.ReplayGluingRows.Block\
      090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove51 v12773/EN.Certificate.ReplayGlu\
      ingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove74 v12538/EN.Certific\
      ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove104 v129\
      91/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
      skMove142;v09508/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMov\
      es.Part0000.maskMove51 v12746/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa\
      4c1b7.MaskMoves.Part0000.maskMove74 v12516/EN.Certificate.ReplayGluingRows.Block090.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove103 v13004/EN.Certificate.ReplayGluingRows\
      .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove142;v09520/EN.Certificate.Re\
      playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove50 v12753/EN.C\
      ertificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove7\
      4 v12528/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      000.maskMove103 v13011/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
      askMoves.Part0001.maskMove142;v09513/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
      b657caa4c1b7.MaskMoves.Part0000.maskMove50 v12759/EN.Certificate.ReplayGluingRows.Block0\
      90.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove74 v12521/EN.Certificate.ReplayGlui\
      ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove103 v12972/EN.Certific\
      ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove142;v095\
      20/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
      skMove51 v12789/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMove\
      s.Part0000.maskMove74 v12528/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0000.maskMove104 v13017/EN.Certificate.ReplayGluingRows.Block090.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove142;v10288/EN.Certificate.ReplayGluingRows\
      .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove53 v13484/EN.Certificate.Rep\
      layGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove77 v14670/EN.Ce\
      rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove10\
      9 v14851/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      001.maskMove145;v10319/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
      askMoves.Part0000.maskMove53 v13538/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb\
      657caa4c1b7.MaskMoves.Part0000.maskMove78 v14666/EN.Certificate.ReplayGluingRows.Block09\
      0.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove108 v14876/EN.Certificate.ReplayGlui\
      ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove145;v10354/EN.Certific\
      ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove53 v1351\
      9/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mas\
      kMove78 v14649/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0000.maskMove109 v14869/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0001.maskMove144;v10359/EN.Certificate.ReplayGluingRows.Block090.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove52 v13465/EN.Certificate.ReplayGluingRows.\
      Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove78 v14654/EN.Certificate.Repl\
      ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v14773/EN.Ce\
      rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove14\
      5;v10366/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      000.maskMove52 v13526/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Ma\
      skMoves.Part0000.maskMove78 v14659/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0000.maskMove109 v14862/EN.Certificate.ReplayGluingRows.Block09\
      0.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove144;v10359/EN.Certificate.ReplayGlui\
      ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove53 v13552/EN.Certifica\
      te.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove78 v14654\
      /EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
      Move110 v14819/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0001.maskMove145"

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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template9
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template9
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template9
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template9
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
    ";;;;;v01293 v02049;v02662 v02958;v02641 v03034;v02675 v02958;v02565 v02861;v07581 v12766 v1028\
    8 v13484;v07570 v12759 v10281 v13472;v07616 v12773 v10300 v13491;v07601 v12753 v10281 v13465;v\
    02663 v02959;v08320 v08873 v10300 v10509;v02642 v03035;v08253 v08747 v10293 v10516;v02676 v029\
    61;v08260 v08698 v10288 v10495;v08284 v08789 v10300 v10523;v02566 v02862;v08301 v08852 v10293 \
    v10502;v09560 v12773 v12559 v12901;v09513 v12780 v12521 v12908;v09553 v12785 v12559 v12915;v09\
    548 v12766 v12556 v12894;v09541 v12789 v12549 v12922;v10300 v13512 v14681 v14833;v10333 v1359\
    2 v14670 v14851;v10366 v13559 v14659 v14844;v10392 v13512 v14670 v14745;v10406 v13592 v14681 v\
    14837;v10380 v13611 v14659 v14794"

/-- The serialization and relabeling witnesses for row 005 from column 000. -/
noncomputable def Row005From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;v01293/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove11 v02049/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove25;v02662/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove13 v02958/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove27;v02641/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove13 v03034/EN.Certificate.ReplayGluingRows.Block090.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove27;v02675/EN.Certificate.ReplayGluingRows.Block090\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove13 v02958/EN.Certificate.ReplayGluingRows.B\
    lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove28;v02565/EN.Certificate.ReplayGluin\
    gRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove13 v02861/EN.Certificate.Repl\
    ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove27;v07581/EN.Certifica\
    te.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove43 v12766/EN.Ce\
    rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove69 v1028\
    8/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove9\
    7 v13484/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove133;v07570/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove44 v12759/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove69 v10281/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove97 v13472/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove133;v07616/EN.Certificate.ReplayGluingRows.Block090.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove44 v12773/EN.Certificate.ReplayGluingRows.Block090.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove69 v10300/EN.Certificate.ReplayGluingRows.Bl\
    ock090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove98 v13491/EN.Certificate.ReplayGluing\
    Rows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove133;v07601/EN.Certificate.Repl\
    ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove44 v12753/EN.Certifica\
    te.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove69 v10281/EN.Ce\
    rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove98 v1346\
    5/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove1\
    33;v02663/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove13 v02959/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove27;v08320/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove48 v08873/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove73 v10300/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0000.maskMove102 v10509/EN.Certificate.ReplayGluingRows.Block090.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove141;v02642/EN.Certificate.ReplayGluingRows.Block090\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove13 v03035/EN.Certificate.ReplayGluingRows.B\
    lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove27;v08253/EN.Certificate.ReplayGluin\
    gRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove48 v08747/EN.Certificate.Repl\
    ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove73 v10293/EN.Certifica\
    te.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove101 v10516/EN.C\
    ertificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove141;v02\
    676/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
    e13 v02961/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove28;v08260/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove49 v08698/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove73 v10288/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove102 v10495/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove141;v08284/EN.Certificate.ReplayGluingRows.Block090.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove48 v08789/EN.Certificate.ReplayGluingRows.Block09\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove73 v10300/EN.Certificate.ReplayGluingRows.\
    Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove101 v10523/EN.Certificate.ReplayGlu\
    ingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove141;v02566/EN.Certificate.R\
    eplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove13 v02862/EN.Certif\
    icate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove27;v08301/EN\
    .Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove48 v0\
    8852/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve73 v10293/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove102 v10502/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove141;v09560/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove51 v12773/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove76 v12559/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove105 v12901/EN.Certificate.ReplayGluingRows.Block090.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove142;v09513/EN.Certificate.ReplayGluingRows.Bloc\
    k090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove51 v12780/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove74 v12521/EN.Certificate.ReplayG\
    luingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove104 v12908/EN.Certificate\
    .ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove142;v09553/EN.Cer\
    tificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove51 v12785\
    /EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove7\
    5 v12559/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove104 v12915/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove142;v09548/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove51 v12766/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove76 v12556/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove103 v12894/EN.Certificate.ReplayGluingRows.Block090.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove142;v09541/EN.Certificate.ReplayGluingRows.Block09\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove51 v12789/EN.Certificate.ReplayGluingRows.\
    Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove76 v12549/EN.Certificate.ReplayGlui\
    ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove104 v12922/EN.Certificate.Re\
    playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove142;v10300/EN.Certif\
    icate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove53 v13512/EN\
    .Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove77 v1\
    4681/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve108 v14833/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove145;v10333/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove53 v13592/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove77 v14670/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove108 v14851/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove144;v10366/EN.Certificate.ReplayGluingRows.Block090.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove53 v13559/EN.Certificate.ReplayGluingRows.Bloc\
    k090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove78 v14659/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove110 v14844/EN.Certificate.Replay\
    GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove144;v10392/EN.Certificat\
    e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove52 v13512/EN.Cer\
    tificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove78 v14670\
    /EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove11\
    1 v14745/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove145;v10406/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove53 v13592/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove78 v14681/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove111 v14837/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove144;v10380/EN.Certificate.ReplayGluingRows.Block090.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove53 v13611/EN.Certificate.ReplayGluingRows.Block090\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove77 v14659/EN.Certificate.ReplayGluingRows.B\
    lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove112 v14794/EN.Certificate.ReplayGlui\
    ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove145"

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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template9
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template9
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template9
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template9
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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

end EN.Certificate.ReplayGluingRows.Block090.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block090.Rows000From000

open EN.Certificate.ReplayGluingRows.Block090
    EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 006 starting at column 000. -/
noncomputable def Row006From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;v03234 v03480;v03246 v03492;v03176 v03422;v03176 v03422;v10281 v13472 v13465 v14615;v102\
    88 v13484 v13484 v14622;v10300 v13491 v13512 v14627;v10300 v13512 v13491 v14627;v03237 v03483;\
    v08472 v09082 v10572 v10865;v03249 v03495;v08411 v08995 v10551 v10844;v03182 v03428;v08385 v08\
    963 v10544 v10837;v08431 v09021 v10558 v10851;v03179 v03425;v08458 v09068 v10565 v10858;v1003\
    7 v13115 v12717 v13300;v09841 v13075 v12632 v13306;v09967 v13075 v12724 v13306;v09932 v13111 v\
    12696 v13294;v10016 v13121 v12728 v13313;v11203 v13972 v14759 v14995;v11209 v13978 v14773 v150\
    09;v11095 v13907 v14752 v14988;v11142 v13860 v14741 v14974;v11176 v13939 v14745 v14981;v11223 \
    v13999 v14766 v15002"

/-- The serialization and relabeling witnesses for row 006 from column 000. -/
noncomputable def Row006From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;v03234/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove15 v03480/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove29;v03246/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove15 v03492/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove29;v03176/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove16 v03422/EN.Certificate.ReplayGluingRows.Block090.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove30;v03176/EN.Certificate.ReplayGluingRows.Block09\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove18 v03422/EN.Certificate.ReplayGluingRows.\
    Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove32;v10281/EN.Certificate.ReplayGlui\
    ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove47 v13472/EN.Certificate.Rep\
    layGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove71 v13465/EN.Certific\
    ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove99 v14615/EN.C\
    ertificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove136;v10\
    288/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
    e47 v13484/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove71 v13484/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove99 v14622/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove135;v10300/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove46 v13491/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove71 v13512/EN.Certificate.ReplayGluingRows.Block090.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove99 v14627/EN.Certificate.ReplayGluingRows.Block090\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove135;v10300/EN.Certificate.ReplayGluingRows.\
    Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove47 v13512/EN.Certificate.ReplayGlui\
    ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove71 v13491/EN.Certificate.Rep\
    layGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove99 v14627/EN.Certific\
    ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove136;v03237/EN.\
    Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove17 v03\
    483/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
    e31;v08472/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove54 v09082/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove79 v10572/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove113 v10865/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove146;v03249/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove17 v03495/EN.Certificate.ReplayGluingRows.Block090.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove31;v08411/EN.Certificate.ReplayGluingRows.Block09\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove54 v08995/EN.Certificate.ReplayGluingRows.\
    Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove79 v10551/EN.Certificate.ReplayGlui\
    ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove113 v10844/EN.Certificate.Re\
    playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove146;v03182/EN.Certif\
    icate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove16 v03428/EN\
    .Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove30;v0\
    8385/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve55 v08963/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove80 v10544/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove113 v10837/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove146;v08431/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove54 v09021/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove79 v10558/EN.Certificate.ReplayGluingRows.Block090.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove113 v10851/EN.Certificate.ReplayGluingRows.Block\
    090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove146;v03179/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove18 v03425/EN.Certificate.ReplayG\
    luingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove32;v08458/EN.Certificate.\
    ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove55 v09068/EN.Certi\
    ficate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove80 v10565/E\
    N.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove113 \
    v10858/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move146;v10037/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    000.maskMove56 v13115/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0000.maskMove83 v12717/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove115 v13300/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove148;v09841/EN.Certificate.ReplayGluingRows.Block090.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0000.maskMove56 v13075/EN.Certificate.ReplayGluingRows.Block090.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove81 v12632/EN.Certificate.ReplayGluingRows.Blo\
    ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove114 v13306/EN.Certificate.ReplayGluing\
    Rows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove148;v09967/EN.Certificate.Repl\
    ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove56 v13075/EN.Certifica\
    te.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove82 v12724/EN.Ce\
    rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove114 v133\
    06/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    149;v09932/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove56 v13111/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove81 v12696/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove114 v13294/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove148;v10016/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove56 v13121/EN.Certificate.ReplayGluingRows.Block090.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove83 v12728/EN.Certificate.ReplayGluingRows.Block09\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove115 v13313/EN.Certificate.ReplayGluingRows\
    .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove148;v11203/EN.Certificate.ReplayGl\
    uingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v13972/EN.Certificate.R\
    eplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v14759/EN.Certif\
    icate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove117 v14995/E\
    N.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove150;\
    v11209/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move57 v13978/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove84 v14773/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove117 v15009/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove150;v11095/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove57 v13907/EN.Certificate.ReplayGluingRows.Block090.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove84 v14752/EN.Certificate.ReplayGluingRows.Block090.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove117 v14988/EN.Certificate.ReplayGluingRows.Blo\
    ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove150;v11142/EN.Certificate.ReplayGluing\
    Rows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove58 v13860/EN.Certificate.Repla\
    yGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove85 v14741/EN.Certificat\
    e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove117 v14974/EN.Ce\
    rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove150;v111\
    76/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    57 v13939/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove84 v14745/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove117 v14981/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove150;v11223/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove57 v13999/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove84 v14766/EN.Certificate.ReplayGluingRows.Block090.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove117 v15002/EN.Certificate.ReplayGluingRows.Block09\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove150"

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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
    ";;;;;;;v03262 v03508;v03197 v03443;v03197 v03443;v10319 v13538 v13533 v14644;v10354 v13519 v13\
    519 v14634;v10366 v13526 v13559 v14639;v10366 v13559 v13526 v14639;v03249 v03495;v08411 v0899\
    5 v10677 v10910;v03265 v03511;v08392 v08970 v10656 v10891;v03203 v03449;v08350 v08921 v10628 v\
    10877;v08398 v08976 v10663 v10898;v03200 v03446;v08404 v08988 v10670 v10905;v09848 v13082 v126\
    39 v13350;v09799 v13055 v12586 v13363;v09820 v13062 v12607 v13370;v09813 v13068 v12600 v13331;\
    v09834 v13098 v12621 v13376;v11095 v13907 v14805 v15088;v11102 v13914 v14812 v15114;v11076 v13\
    895 v14780 v15102;v11082 v13839 v14727 v15057;v11089 v13901 v14787 v15076;v11108 v13926 v1481\
    9 v15109"

/-- The serialization and relabeling witnesses for row 007 from column 000. -/
noncomputable def Row007From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;v03262/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove15 v03508/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove29;v03197/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove16 v03443/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove30;v03197/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove18 v03443/EN.Certificate.ReplayGluingRows.Block090.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove32;v10319/EN.Certificate.ReplayGluingRows.Block0\
    90.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove47 v13538/EN.Certificate.ReplayGluingRows\
    .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove72 v13533/EN.Certificate.ReplayGlu\
    ingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove100 v14644/EN.Certificate.R\
    eplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove136;v10354/EN.Certi\
    ficate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove47 v13519/E\
    N.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove72 v\
    13519/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove100 v14634/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove137;v10366/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0000.maskMove46 v13526/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove72 v13559/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove100 v14639/EN.Certificate.ReplayGluingRows.Block090.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0001.maskMove137;v10366/EN.Certificate.ReplayGluingRows.Block090.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove47 v13559/EN.Certificate.ReplayGluingRows.Blo\
    ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove72 v13526/EN.Certificate.ReplayGluingR\
    ows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove100 v14639/EN.Certificate.Repla\
    yGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove138;v03249/EN.Certifica\
    te.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove18 v03495/EN.Ce\
    rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove32;v0841\
    1/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove5\
    5 v08995/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove80 v10677/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove113 v10910/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0001.maskMove146;v03265/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove17 v03511/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove31;v08392/EN.Certificate.ReplayGluingRows.Block090.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove54 v08970/EN.Certificate.ReplayGluingRows.Block090.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove79 v10656/EN.Certificate.ReplayGluingRows.Bl\
    ock090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove113 v10891/EN.Certificate.ReplayGluin\
    gRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove146;v03203/EN.Certificate.Rep\
    layGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove16 v03449/EN.Certific\
    ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove30;v08350/EN.C\
    ertificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove55 v089\
    21/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    80 v10628/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove113 v10877/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0001.maskMove146;v08398/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove54 v08976/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove79 v10663/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove113 v10898/EN.Certificate.ReplayGluingRows.Block090.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove146;v03200/EN.Certificate.ReplayGluingRows.Block0\
    90.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove18 v03446/EN.Certificate.ReplayGluingRows\
    .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove32;v08404/EN.Certificate.ReplayGlu\
    ingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove55 v08988/EN.Certificate.Re\
    playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove80 v10670/EN.Certifi\
    cate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove113 v10905/EN\
    .Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove147;v\
    09848/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove56 v13082/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove81 v12639/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove114 v13350/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove148;v09799/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove56 v13055/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove81 v12586/EN.Certificate.ReplayGluingRows.Block090.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove114 v13363/EN.Certificate.ReplayGluingRows.Bloc\
    k090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove148;v09820/EN.Certificate.ReplayGluingR\
    ows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove56 v13062/EN.Certificate.Replay\
    GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove81 v12607/EN.Certificate\
    .ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove114 v13370/EN.Cer\
    tificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove148;v0981\
    3/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove5\
    6 v13068/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove81 v12600/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove114 v13331/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0001.maskMove148;v09834/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove56 v13098/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove81 v12621/EN.Certificate.ReplayGluingRows.Block090.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove114 v13376/EN.Certificate.ReplayGluingRows.Block090\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove148;v11095/EN.Certificate.ReplayGluingRows.\
    Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove58 v13907/EN.Certificate.ReplayGlui\
    ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove85 v14805/EN.Certificate.Rep\
    layGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v15088/EN.Certifi\
    cate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove151;v11102/EN\
    .Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v1\
    3914/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve84 v14812/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove116 v15114/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove150;v11076/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove57 v13895/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove84 v14780/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove116 v15102/EN.Certificate.ReplayGluingRows.Block090.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove150;v11082/EN.Certificate.ReplayGluingRows.Bloc\
    k090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove58 v13839/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove85 v14727/EN.Certificate.ReplayG\
    luingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v15057/EN.Certificate\
    .ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove150;v11089/EN.Cer\
    tificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v13901\
    /EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove8\
    4 v14787/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove116 v15076/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove150;v11108/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove58 v13926/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove85 v14819/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove116 v15109/EN.Certificate.ReplayGluingRows.Block090.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove151"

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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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

end EN.Certificate.ReplayGluingRows.Block090.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block090.Rows008From000

open EN.Certificate.ReplayGluingRows.Block090
    EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 008 starting at column 000. -/
noncomputable def Row008From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;v03147 v03393;v03163 v03409;v10340 v13491 v13545 v14627;v10359 v13465 v13552 v14615;v1\
    0380 v13472 v13611 v14615;v10392 v13512 v13585 v14627;v03182 v03428;v08385 v08963 v10467 v1078\
    7;v03203 v03449;v08350 v08921 v10446 v10766;v03153 v03399;v08344 v08915 v10439 v10759;v08357 v\
    08928 v10453 v10773;v03166 v03412;v08378 v08956 v10460 v10780;v09897 v13047 v12664 v13214;v098\
    06 v13034 v12593 v13220;v09869 v13034 v12657 v13220;v09862 v13041 v12650 v13208;v09883 v13051 \
    v12664 v13227;v11142 v13860 v14709 v14934;v11149 v13867 v14713 v14948;v11082 v13839 v14695 v14\
    927;v11122 v13833 v14688 v14913;v11128 v13846 v14702 v14920;v11163 v13888 v14713 v14941"

/-- The serialization and relabeling witnesses for row 008 from column 000. -/
noncomputable def Row008From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;v03147/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.\
      Part0000.maskMove15 v03393/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
      b7.MaskMoves.Part0000.maskMove29;v03163/EN.Certificate.ReplayGluingRows.Block090.SharedR\
      owsb657caa4c1b7.MaskMoves.Part0000.maskMove15 v03409/EN.Certificate.ReplayGluingRows.Blo\
      ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove29;v10340/EN.Certificate.ReplayG\
      luingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove47 v13491/EN.Certif\
      icate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove72 v13\
      545/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
      askMove99 v14627/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMov\
      es.Part0001.maskMove137;v10359/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0000.maskMove46 v13465/EN.Certificate.ReplayGluingRows.Block090.Sha\
      redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove72 v13552/EN.Certificate.ReplayGluingRows\
      .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove100 v14615/EN.Certificate.Re\
      playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove137;v10380/EN.\
      Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
      46 v13472/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part\
      0000.maskMove72 v13611/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
      askMoves.Part0000.maskMove99 v14615/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb\
      657caa4c1b7.MaskMoves.Part0001.maskMove139;v10392/EN.Certificate.ReplayGluingRows.Block0\
      90.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove46 v13512/EN.Certificate.ReplayGlui\
      ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove72 v13585/EN.Certifica\
      te.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove100 v1462\
      7/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mas\
      kMove139;v03182/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMove\
      s.Part0000.maskMove15 v03428/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0000.maskMove29;v08385/EN.Certificate.ReplayGluingRows.Block090.Share\
      dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove54 v08963/EN.Certificate.ReplayGluingRows.B\
      lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove79 v10467/EN.Certificate.Repla\
      yGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove113 v10787/EN.Cer\
      tificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove146\
      \x3bv03203/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0000.maskMove15 v03449/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.\
      MaskMoves.Part0000.maskMove29;v08350/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
      b657caa4c1b7.MaskMoves.Part0000.maskMove54 v08921/EN.Certificate.ReplayGluingRows.Block0\
      90.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove79 v10446/EN.Certificate.ReplayGlui\
      ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove113 v10766/EN.Certific\
      ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove146;v031\
      53/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
      skMove15 v03399/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMove\
      s.Part0000.maskMove29;v08344/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0000.maskMove54 v08915/EN.Certificate.ReplayGluingRows.Block090.Share\
      dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove79 v10439/EN.Certificate.ReplayGluingRows.B\
      lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove113 v10759/EN.Certificate.Repl\
      ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove146;v08357/EN.Ce\
      rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove5\
      4 v08928/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      000.maskMove79 v10453/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Ma\
      skMoves.Part0000.maskMove113 v10773/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb\
      657caa4c1b7.MaskMoves.Part0001.maskMove146;v03166/EN.Certificate.ReplayGluingRows.Block0\
      90.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove18 v03412/EN.Certificate.ReplayGlui\
      ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove32;v08378/EN.Certifica\
      te.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove54 v08956\
      /EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
      Move79 v10460/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.\
      Part0000.maskMove113 v10780/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c\
      1b7.MaskMoves.Part0001.maskMove146;v09897/EN.Certificate.ReplayGluingRows.Block090.Share\
      dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove56 v13047/EN.Certificate.ReplayGluingRows.B\
      lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove81 v12664/EN.Certificate.Repla\
      yGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove115 v13214/EN.Cer\
      tificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove148\
      \x3bv09806/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0000.maskMove56 v13034/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.\
      MaskMoves.Part0000.maskMove81 v12593/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
      b657caa4c1b7.MaskMoves.Part0000.maskMove114 v13220/EN.Certificate.ReplayGluingRows.Block\
      090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove148;v09869/EN.Certificate.ReplayGl\
      uingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove56 v13034/EN.Certifi\
      cate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove82 v126\
      57/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
      skMove114 v13220/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMov\
      es.Part0001.maskMove149;v09862/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0000.maskMove56 v13041/EN.Certificate.ReplayGluingRows.Block090.Sha\
      redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove81 v12650/EN.Certificate.ReplayGluingRows\
      .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove114 v13208/EN.Certificate.Re\
      playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove148;v09883/EN.\
      Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
      56 v13051/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part\
      0000.maskMove81 v12664/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
      askMoves.Part0000.maskMove114 v13227/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
      b657caa4c1b7.MaskMoves.Part0001.maskMove148;v11142/EN.Certificate.ReplayGluingRows.Block\
      090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v13860/EN.Certificate.ReplayGlu\
      ingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v14709/EN.Certific\
      ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove117 v149\
      34/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
      skMove150;v11149/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMov\
      es.Part0000.maskMove57 v13867/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa\
      4c1b7.MaskMoves.Part0000.maskMove84 v14713/EN.Certificate.ReplayGluingRows.Block090.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v14948/EN.Certificate.ReplayGluingRows\
      .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove150;v11082/EN.Certificate.Re\
      playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v13839/EN.C\
      ertificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove8\
      4 v14695/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      000.maskMove116 v14927/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
      askMoves.Part0001.maskMove150;v11122/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
      b657caa4c1b7.MaskMoves.Part0000.maskMove57 v13833/EN.Certificate.ReplayGluingRows.Block0\
      90.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v14688/EN.Certificate.ReplayGlui\
      ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v14913/EN.Certific\
      ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove150;v111\
      28/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
      skMove57 v13846/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMove\
      s.Part0000.maskMove84 v14702/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0000.maskMove116 v14920/EN.Certificate.ReplayGluingRows.Block090.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove150;v11163/EN.Certificate.ReplayGluingRows\
      .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v13888/EN.Certificate.Rep\
      layGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v14713/EN.Ce\
      rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove11\
      7 v14941/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      001.maskMove150"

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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
    ";;;;;;;;;v03147 v03393;v10326 v13578 v13484 v14622;v10359 v13552 v13465 v14615;v10392 v13\
      585 v13512 v14627;v10380 v13611 v13472 v14615;v03179 v03425;v08458 v09068 v10523 v10818;\
      v03200 v03446;v08404 v08988 v10502 v10811;v03166 v03412;v08378 v08956 v10495 v10806;v084\
      24 v09014 v10509 v10818;v03150 v03396;v08452 v09062 v10516 v10811;v10002 v13082 v12689 v\
      13260;v09827 v13089 v12614 v13267;v09953 v13094 v12696 v13274;v09918 v13075 v12685 v1325\
      3;v09988 v13098 v12703 v13281;v11223 v13999 v14837 v15026;v11236 v14018 v14851 v15040;v1\
      1108 v13926 v14794 v15033;v11163 v13888 v14745 v15021;v11189 v13958 v14833 v15026;v1125\
      0 v14045 v14844 v15033"

/-- The serialization and relabeling witnesses for row 009 from column 000. -/
noncomputable def Row009From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;v03147/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove17 v03393/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove31;v10326/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove47 v13578/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove71 v13484/EN.Certificate.ReplayGluingRows.Block090.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove100 v14622/EN.Certificate.ReplayGluingRows.Block090.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove138;v10359/EN.Certificate.ReplayGluingRows.Bl\
    ock090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove47 v13552/EN.Certificate.ReplayGluing\
    Rows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove72 v13465/EN.Certificate.Repla\
    yGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove100 v14615/EN.Certifica\
    te.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove138;v10392/EN.C\
    ertificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove47 v135\
    85/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    72 v13512/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove100 v14627/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0001.maskMove140;v10380/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove47 v13611/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove71 v13472/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove100 v14615/EN.Certificate.ReplayGluingRows.Block090.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove140;v03179/EN.Certificate.ReplayGluingRows.Block0\
    90.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove17 v03425/EN.Certificate.ReplayGluingRows\
    .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove31;v08458/EN.Certificate.ReplayGlu\
    ingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove54 v09068/EN.Certificate.Re\
    playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove79 v10523/EN.Certifi\
    cate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove113 v10818/EN\
    .Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove147;v\
    03200/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove17 v03446/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove31;v08404/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove54 v08988/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove79 v10502/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove113 v10811/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0001.maskMove146;v03166/EN.Certificate.ReplayGluingRows.Block090.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove17 v03412/EN.Certificate.ReplayGluingRows.Block\
    090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove31;v08378/EN.Certificate.ReplayGluingRow\
    s.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove55 v08956/EN.Certificate.ReplayGl\
    uingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove80 v10495/EN.Certificate.R\
    eplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove113 v10806/EN.Certi\
    ficate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove147;v08424/\
    EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove54 \
    v09014/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move79 v10509/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove113 v10818/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0001.maskMove146;v03150/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove17 v03396/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove31;v08452/EN.Certificate.ReplayGluingRows.Block090.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove54 v09062/EN.Certificate.ReplayGluingRows.Block090.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove79 v10516/EN.Certificate.ReplayGluingRows.Bloc\
    k090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove113 v10811/EN.Certificate.ReplayGluingR\
    ows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove147;v10002/EN.Certificate.Repla\
    yGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove56 v13082/EN.Certificat\
    e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove83 v12689/EN.Cer\
    tificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove115 v1326\
    0/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove1\
    48;v09827/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove56 v13089/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove81 v12614/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove114 v13267/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove148;v09953/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove56 v13094/EN.Certificate.ReplayGluingRows.Block090.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove82 v12696/EN.Certificate.ReplayGluingRows.Block090\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove115 v13274/EN.Certificate.ReplayGluingRows.\
    Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove148;v09918/EN.Certificate.ReplayGlu\
    ingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove56 v13075/EN.Certificate.Re\
    playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove83 v12685/EN.Certifi\
    cate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove114 v13253/EN\
    .Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove148;v\
    09988/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove56 v13098/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove83 v12703/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove115 v13281/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove148;v11223/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove58 v13999/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove85 v14837/EN.Certificate.ReplayGluingRows.Block090.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove117 v15026/EN.Certificate.ReplayGluingRows.Bloc\
    k090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove151;v11236/EN.Certificate.ReplayGluingR\
    ows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v14018/EN.Certificate.Replay\
    GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v14851/EN.Certificate\
    .ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove117 v15040/EN.Cer\
    tificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove151;v1110\
    8/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove5\
    7 v13926/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove84 v14794/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove116 v15033/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0001.maskMove150;v11163/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove58 v13888/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove85 v14745/EN.Certificate.ReplayGluingRows.Block090.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v15021/EN.Certificate.ReplayGluingRows.Block090\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove151;v11189/EN.Certificate.ReplayGluingRows.\
    Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v13958/EN.Certificate.ReplayGlui\
    ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v14833/EN.Certificate.Rep\
    layGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove117 v15026/EN.Certifi\
    cate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove150;v11250/EN\
    .Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v1\
    4045/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve84 v14844/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove117 v15033/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove151"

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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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

end EN.Certificate.ReplayGluingRows.Block090.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block090.Rows008From000

open EN.Certificate.ReplayGluingRows.Block090
    EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 010 starting at column 000. -/
noncomputable def Row010From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;v19941 v23785 v27936 v33396 v27936 v33396 v41136 v41920 v23777 v44806 v33375 v4\
      5131 v33375 v45131 v41915 v46381;v19943 v23786 v27946 v33405 v27938 v33397 v41123 v4191\
      0 v23779 v44808 v33388 v45143 v33378 v45133 v41909 v46385;v19946 v23788 v27949 v33406 v2\
      7942 v33399 v41130 v41913 v23782 v44809 v33391 v45147 v33384 v45134 v41918 v46382;v1994\
      4 v23789 v27948 v33411 v27939 v33400 v41128 v41922 v23780 v44811 v33390 v45144 v33379 v4\
      5137 v41911 v46384;v10285 v13477 v13468 v14618;v19130 v22991 v27957 v29408 v26197 v2704\
      1 v33433 v33971 v32588 v38328 v41126 v41256 v37069 v38856 v41923 v41965;v10323 v13544 v1\
      3535 v14646;v19104 v22970 v27940 v29366 v26176 v27029 v33403 v33961 v32590 v38310 v4112\
      7 v41252 v37064 v38852 v41921 v41974;v10344 v13497 v13548 v14632;v19112 v22961 v27942 v2\
      9356 v26167 v27020 v33384 v33943 v32595 v38301 v41130 v41234 v37065 v38843 v41918 v41958\
      \x3bv19125 v22985 v27948 v29383 v26191 v27035 v33411 v33967 v32594 v38318 v41128 v41247 \
      v37066 v38853 v41922 v41972;v10330 v13583 v13486 v14623;v19138 v23002 v27963 v29411 v262\
      07 v27046 v33438 v33973 v32591 v38329 v41132 v41259 v37067 v38855 v41922 v41963;v20160 v\
      23796 v28574 v32885 v29084 v33420 v40981 v41262 v31343 v44815 v38342 v44924 v38876 v4515\
      2 v45148 v45451;v20139 v23780 v28539 v32858 v29085 v33389 v40965 v41226 v31315 v44811 v3\
      8297 v44904 v38878 v45142 v45142 v45452;v20145 v23780 v28556 v32858 v29086 v33379 v4095\
      8 v41196 v31339 v44811 v38324 v44904 v38882 v45137 v45146 v45438;v20152 v23788 v28548 v3\
      2867 v29088 v33406 v40973 v41217 v31335 v44809 v38307 v44912 v38883 v45147 v45145 v45448\
      \x3bv20162 v23798 v28580 v32892 v29089 v33422 v40984 v41259 v31328 v44818 v38337 v44921 \
      v38879 v45156 v45144 v45453;v20465 v23958 v30009 v34078 v29348 v33934 v41231 v41956 v328\
      54 v44894 v41210 v45445 v39437 v45297 v46373 v46419;v20479 v23973 v30001 v34084 v29360 v\
      33955 v41244 v41970 v32853 v44896 v41189 v45434 v39438 v45299 v46366 v46449;v20480 v2396\
      8 v29995 v34044 v29361 v33948 v41204 v41947 v32856 v44899 v41221 v45425 v39440 v45302 v4\
      6383 v46446;v20481 v23961 v30004 v34033 v29362 v33938 v41193 v41931 v32861 v44898 v4122\
      2 v45418 v39444 v45301 v46371 v46407;v20483 v23975 v30011 v34054 v29364 v33957 v41214 v4\
      1938 v32860 v44900 v41220 v45414 v39445 v45303 v46376 v46434;v20484 v23976 v30018 v3409\
      3 v29365 v33958 v41250 v41963 v32857 v44902 v41227 v45453 v39441 v45306 v46384 v46425"

/-- Consecutive entries of Row010From000Witnesses, part 0. -/
noncomputable def Row010From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;v19941/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
    .Par\
    t0001.maskMove165 v23785/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove186 v27936/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove219 v33396/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove232 v27936/EN.Certificate.ReplayGluingRows.Block090.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove246 v33396/EN.Certificate.ReplayGluingRows.Block\
    090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 v41136/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v41920/EN.Certificate.Replay\
    GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove288 v23777/EN.Certificat\
    e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove310 v44806/EN.Ce\
    rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove332 v333\
    75/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    369 v45131/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove382 v33375/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove399 v45131/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove413 v41915/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove430 v46381/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove461;v19943/EN.Certificate.ReplayGluingRows.Block090.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove165 v23786/EN.Certificate.ReplayGluingRows.Blo\
    ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove186 v27946/EN.Certificate.ReplayGluing\
    Rows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove219 v33405/EN.Certificate.Repl\
    ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove232 v27938/EN.Certific\
    ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove246 v33397/EN.\
    Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 v4\
    1123/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve272 v41910/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove287 v23779/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove310 v44808/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove332 v33388/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove369 v45143/EN.Certificate.ReplayGluingRows.Block090.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v33378/EN.Certificate.ReplayGluingRows.Block090.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove399 v45133/EN.Certificate.ReplayGluingRows.B\
    lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove413 v41909/EN.Certificate.ReplayGlui\
    ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove430 v46385/EN.Certificate.Re\
    playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove461;v19946/EN.Certif\
    icate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove165 v23788/E\
    N.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove186 \
    v27949/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move219 v33406/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove232 v27942/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove246 v33399/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove256 v41130/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove271 v41913/EN.Certificate.ReplayGluingRows.Block090.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove289 v23782/EN.Certificate.ReplayGluingRows.Block09\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove310 v44809/EN.Certificate.ReplayGluingRows\
    .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove332 v33391/EN.Certificate.ReplayGl\
    uingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove369 v45147/EN.Certificate.\
    ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v33384/EN.Cert\
    ificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove399 v45134\
    /EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove41\
    3 v41918/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove430 v46382/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove461;v19944/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove166 v23789/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove188 v27948/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove219 v33411/EN.Certificate.ReplayGluingRows.Block090.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove232 v27939/EN.Certificate.ReplayGluingRows.Block\
    090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove246 v33400/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 v41128/EN.Certificate.Replay\
    GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove273 v41922/EN.Certificat\
    e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove289 v23780/EN.Ce\
    rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove312 v448\
    11/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    334 v33390/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove369 v45144/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove383 v33379/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove399 v45137/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove413 v41911/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove433 v46384/EN.Certificate.ReplayGluingRows.Block090.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove461;v10285/EN.Certificate.ReplayGluingRows.Blo\
    ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove60 v13477/EN.Certificate.ReplayGluingR\
    ows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove118 v13468/EN.Certificate.Repla\
    yGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove152 v14618/EN.Certifica\
    te.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove156;v19130/EN.C\
    ertificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove167 v22\
    991/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMov\
    e189 v27957/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001\
    .maskMove220 v29408/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove233 v26197/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove247 v27041/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0002.maskMove257 v33433/EN.Certificate.ReplayGluingRows.Block090.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0002.maskMove274 v33971/EN.Certificate.ReplayGluingRows.Block090.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove292 v32588/EN.Certificate.ReplayGluingRows.Bl\
    ock090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove313 v38328/EN.Certificate.ReplayGluin\
    gRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v41126/EN.Certificate.Rep\
    layGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove370 v41256/EN.Certifi\
    cate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove384 v37069/EN\
    .Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove401 v\
    38856/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskM\
    ove416 v41923/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    03.maskMove438 v41965/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0003.maskMove463;v10323/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove60 v13544/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove119 v13535/EN.Certificate.ReplayGluingRows.Block090.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove153 v14646/EN.Certificate.ReplayGluingRows.Block090.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove158;v19104/EN.Certificate.ReplayGluingRows.B\
    lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove167 v22970/EN.Certificate.ReplayGlui\
    ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove189 v27940/EN.Certificate.Re\
    playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove220 v29366/EN.Certif\
    icate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove233 v26176/E\
    N.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove247 \
    v27029/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move257 v33403/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove274 v33961/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove292 v32590/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove313 v38310/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove337 v41127/EN.Certificate.ReplayGluingRows.Block090.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove370 v41252/EN.Certificate.ReplayGluingRows.Block09\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove384 v37064/EN.Certificate.ReplayGluingRows\
    .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove400 v38852/EN.Certificate.ReplayGl\
    uingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove415 v41921/EN.Certificate.\
    ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove437 v41974/EN.Cert\
    ificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove463;v10344\
    /EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove6\
    0 v13497/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove119 v13548/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove152 v14632/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove157;v19112/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove167 v22961/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove189 v27942/EN.Certificate.ReplayGluingRows.Block090.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove221 v29356/EN.Certificate.ReplayGluingRows.Block\
    090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove233 v26167/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove247 v27020/EN.Certificate.Replay\
    GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove257 v33384/EN.Certificat\
    e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v33943/EN.Ce\
    rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove292 v325\
    95/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    313 v38301/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove337 v41130/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove370 v41234/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove384 v37065/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove401 v38843/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove415 v41918/EN.Certificate.ReplayGluingRows.Block090.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove436 v41958/EN.Certificate.ReplayGluingRows.Blo\
    ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove463;v19125/EN.Certificate.ReplayGluing\
    Rows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove167 v22985/EN.Certificate.Repl\
    ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove189 v27948/EN.Certific\
    ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove220 v29383/EN.\
    Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove233 v2\
    6191/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve247 v27035/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove257 v33411/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove274 v33967/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove292 v32594/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove313 v38318/EN.Certificate.ReplayGluingRows.Block090.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v41128/EN.Certificate.ReplayGluingRows.Block090.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove370 v41247/EN.Certificate.ReplayGluingRows.B\
    lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove384 v37066/EN.Certificate.ReplayGlui\
    ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove401 v38853/EN.Certificate.Re\
    playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove416 v41922/EN.Certif\
    icate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove437 v41972/E\
    N.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove463;\
    v10330/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move60 v13583/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove118 v13486/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0001.maskMove153 v14623/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0001.maskMove160;v19138/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove167 v23002/EN.Certificate.ReplayGluingRows.Block090.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove189 v27963/EN.Certificate.ReplayGluingRows.Block090\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove220 v29411/EN.Certificate.ReplayGluingRows.\
    Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove233 v26207/EN.Certificate.ReplayGlu\
    ingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove247 v27046/EN.Certificate.R\
    eplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove257 v33438/EN.Certi\
    ficate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v33973/\
    EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove29\
    2 v32591/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove313 v38329/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove337 v41132/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove370 v41259/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove384 v37067/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove401 v38855/EN.Certificate.ReplayGluingRows.Block090.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove416 v41922/EN.Certificate.ReplayGluingRows.Block\
    090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove440 v41963/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove464"

/-- Consecutive entries of Row010From000Witnesses, part 1. -/
noncomputable def Row010From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v20160/EN.Certificate.Replay\
    GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove168 v23796/EN.Certificat\
    e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove190 v28574/EN.Ce\
    rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove222 v328\
    85/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    234 v29084/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove248 v33420/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove259 v40981/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove275 v41262/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove294 v31343/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove314 v44815/EN.Certificate.ReplayGluingRows.Block090.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove338 v38342/EN.Certificate.ReplayGluingRows.Blo\
    ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove374 v44924/EN.Certificate.ReplayGluing\
    Rows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove385 v38876/EN.Certificate.Repl\
    ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove402 v45152/EN.Certific\
    ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove417 v45148/EN.\
    Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove441 v4\
    5451/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve466;v20139/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove168 v23780/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove190 v28539/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove222 v32858/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove234 v29085/EN.Certificate.ReplayGluingRows.Block090.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v33389/EN.Certificate.ReplayGluingRows.Block090.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove259 v40965/EN.Certificate.ReplayGluingRows.B\
    lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v41226/EN.Certificate.ReplayGlui\
    ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v31315/EN.Certificate.Re\
    playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v44811/EN.Certif\
    icate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove341 v38297/E\
    N.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove374 \
    v44904/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move385 v38878/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove403 v45142/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove417 v45142/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove441 v45452/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove466;v20145/EN.Certificate.ReplayGluingRows.Block090.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove168 v23780/EN.Certificate.ReplayGluingRows.Block09\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove192 v28556/EN.Certificate.ReplayGluingRows\
    .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove222 v32858/EN.Certificate.ReplayGl\
    uingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v29086/EN.Certificate.\
    ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v33379/EN.Cert\
    ificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove259 v40958\
    /EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove27\
    5 v41196/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove294 v31339/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove314 v44811/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove343 v38324/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove374 v44904/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove386 v38882/EN.Certificate.ReplayGluingRows.Block090.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove402 v45137/EN.Certificate.ReplayGluingRows.Block\
    090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove418 v45146/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove441 v45438/EN.Certificate.Replay\
    GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove465;v20152/EN.Certificat\
    e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove169 v23788/EN.Ce\
    rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove191 v285\
    48/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    222 v32867/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove234 v29088/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove248 v33406/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove259 v40973/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove275 v41217/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove294 v31335/EN.Certificate.ReplayGluingRows.Block090.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove315 v44809/EN.Certificate.ReplayGluingRows.Blo\
    ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove339 v38307/EN.Certificate.ReplayGluing\
    Rows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove374 v44912/EN.Certificate.Repl\
    ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove385 v38883/EN.Certific\
    ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove402 v45147/EN.\
    Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove418 v4\
    5145/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve441 v45448/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove465;v20162/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove168 v23798/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove190 v28580/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove222 v32892/EN.Certificate.ReplayGluingRows.Block090.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v29089/EN.Certificate.ReplayGluingRows.Block090.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v33422/EN.Certificate.ReplayGluingRows.B\
    lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove259 v40984/EN.Certificate.ReplayGlui\
    ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v41259/EN.Certificate.Re\
    playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v31328/EN.Certif\
    icate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v44818/E\
    N.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove338 \
    v38337/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move374 v44921/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove385 v38879/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove402 v45156/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove417 v45144/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove441 v45453/EN.Certificate.ReplayGluingRows.Block090.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove466;v20465/EN.Certificate.ReplayGluingRows.Block09\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove170 v23958/EN.Certificate.ReplayGluingRows\
    .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove193 v30009/EN.Certificate.ReplayGl\
    uingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove223 v34078/EN.Certificate.\
    ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v29348/EN.Cert\
    ificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove249 v33934\
    /EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove26\
    0 v41231/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove277 v41956/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove295 v32854/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove316 v44894/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove344 v41210/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove375 v45445/EN.Certificate.ReplayGluingRows.Block090.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove388 v39437/EN.Certificate.ReplayGluingRows.Block\
    090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove404 v45297/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove419 v46373/EN.Certificate.Replay\
    GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove443 v46419/EN.Certificat\
    e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove467;v20479/EN.Ce\
    rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove170 v239\
    73/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    193 v30001/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove223 v34084/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove236 v29360/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove249 v33955/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove260 v41244/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove277 v41970/EN.Certificate.ReplayGluingRows.Block090.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 v32853/EN.Certificate.ReplayGluingRows.Blo\
    ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove316 v44896/EN.Certificate.ReplayGluing\
    Rows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove344 v41189/EN.Certificate.Repl\
    ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove375 v45434/EN.Certific\
    ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove388 v39438/EN.\
    Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove404 v4\
    5299/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve419 v46366/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove443 v46449/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove467;v20480/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove170 v23968/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove195 v29995/EN.Certificate.ReplayGluingRows.Block090.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove224 v34044/EN.Certificate.ReplayGluingRows.Block090.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v29361/EN.Certificate.ReplayGluingRows.B\
    lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove249 v33948/EN.Certificate.ReplayGlui\
    ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove261 v41204/EN.Certificate.Re\
    playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove277 v41947/EN.Certif\
    icate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 v32856/E\
    N.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove316 \
    v44899/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move344 v41221/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove375 v45425/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove388 v39440/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove404 v45302/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove419 v46383/EN.Certificate.ReplayGluingRows.Block090.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove443 v46446/EN.Certificate.ReplayGluingRows.Block09\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove467;v20481/EN.Certificate.ReplayGluingRows\
    .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove170 v23961/EN.Certificate.ReplayGl\
    uingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove195 v30004/EN.Certificate.\
    ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove224 v34033/EN.Cert\
    ificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v29362\
    /EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove24\
    9 v33938/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove261 v41193/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove277 v41931/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove295 v32861/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove316 v44898/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove344 v41222/EN.Certificate.ReplayGluingRows.Block090.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove375 v45418/EN.Certificate.ReplayGluingRows.Block\
    090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v39444/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove404 v45301/EN.Certificate.Replay\
    GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove419 v46371/EN.Certificat\
    e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove445 v46407/EN.Ce\
    rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove467;v204\
    83/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    170 v23975/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove193 v30011/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove224 v34054/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove236 v29364/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove249 v33957/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove260 v41214/EN.Certificate.ReplayGluingRows.Block090.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove277 v41938/EN.Certificate.ReplayGluingRows.Blo\
    ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 v32860/EN.Certificate.ReplayGluing\
    Rows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove316 v44900/EN.Certificate.Repl\
    ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove344 v41220/EN.Certific\
    ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove375 v45414/EN.\
    Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove388 v3\
    9445/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve404 v45303/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove419 v46376/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove444 v46434/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove467"

/-- Consecutive entries of Row010From000Witnesses, part 2. -/
noncomputable def Row010From000WitnessesChunk2 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v20484/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove170 v23976/EN.Certificate.ReplayGluingRows.Block090.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove193 v30018/EN.Certificate.ReplayGluingRows.Block090.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove223 v34093/EN.Certificate.ReplayGluingRows.B\
    lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v29365/EN.Certificate.ReplayGlui\
    ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove249 v33958/EN.Certificate.Re\
    playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove260 v41250/EN.Certif\
    icate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove277 v41963/E\
    N.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 \
    v32857/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move316 v44902/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove344 v41227/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove375 v45453/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove388 v39441/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove404 v45306/EN.Certificate.ReplayGluingRows.Block090.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove419 v46384/EN.Certificate.ReplayGluingRows.Block09\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove443 v46425/EN.Certificate.ReplayGluingRows\
    .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove467"

/-- The serialization and relabeling witnesses for row 010 from column 000. -/
noncomputable def Row010From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  Row010From000WitnessesChunk0 ++ Row010From000WitnessesChunk1 ++ Row010From000WitnessesChunk2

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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
    ";;;;;;;;;;;v19947 v23791 v27952 v33412 v27952 v33412 v41121 v41907 v23791 v44819 v33412 v4515\
    8 v33412 v45158 v41907 v46393;v19948 v23792 v27953 v33413 v27954 v33414 v41122 v41908 v23793 v\
    44814 v33415 v45151 v33418 v45159 v41912 v46392;v19948 v23793 v27954 v33418 v27953 v33415 v411\
    22 v41912 v23792 v44814 v33414 v45159 v33413 v45151 v41908 v46392;v10291 v13489 v13487 v14624;\
    v19102 v22968 v27939 v29365 v26174 v27024 v33400 v33958 v32599 v38313 v41128 v41250 v37067 v38\
    855 v41922 v41963;v10357 v13525 v13521 v14636;v19098 v22965 v27934 v29358 v26171 v27021 v3339\
    5 v33954 v32614 v38308 v41135 v41249 v37061 v38850 v41919 v41973;v10364 v13471 v13554 v14620;v\
    19099 v22956 v27935 v29348 v26162 v27015 v33376 v33934 v32619 v38299 v41138 v41231 v37062 v388\
    40 v41917 v41956;v19101 v22967 v27936 v29360 v26173 v27023 v33396 v33955 v32618 v38309 v41136 \
    v41244 v37063 v38851 v41920 v41970;v10363 v13558 v13467 v14617;v19105 v22972 v27943 v29367 v26\
    177 v27026 v33402 v33960 v32615 v38314 v41139 v41251 v37069 v38856 v41923 v41965;v20139 v2378\
    0 v28538 v32857 v29102 v33390 v40966 v41227 v31315 v44811 v38293 v44902 v38879 v45144 v45156 v\
    45453;v20135 v23776 v28533 v32852 v29109 v33385 v40961 v41219 v31310 v44804 v38287 v44893 v388\
    75 v45140 v45150 v45450;v20136 v23777 v28535 v32853 v29110 v33375 v40955 v41189 v31314 v44806 \
    v38290 v44896 v38885 v45131 v45154 v45434;v20137 v23778 v28534 v32854 v29112 v33387 v40963 v41\
    210 v31313 v44805 v38288 v44894 v38884 v45141 v45153 v45445;v20141 v23783 v28541 v32862 v2911\
    3 v33392 v40969 v41225 v31312 v44810 v38292 v44901 v38876 v45148 v45152 v45451;v20466 v23960 v\
    29993 v34042 v29351 v33937 v41201 v41941 v32865 v44908 v41212 v45424 v39451 v45313 v46377 v464\
    13;v20480 v23968 v29994 v34043 v29378 v33949 v41203 v41946 v32856 v44899 v41191 v45422 v39461 \
    v45323 v46368 v46444;v20486 v23965 v29988 v34038 v29385 v33944 v41198 v41939 v32878 v44913 v41\
    236 v45420 v39478 v45320 v46388 v46442;v20487 v23957 v29989 v34027 v29386 v33933 v41187 v4192\
    6 v32882 v44906 v41237 v45410 v39482 v45310 v46367 v46401;v20488 v23966 v29990 v34039 v29388 v\
    33946 v41199 v41933 v32881 v44895 v41229 v45409 v39483 v45321 v46374 v46428;v20489 v23970 v299\
    98 v34048 v29389 v33951 v41205 v41943 v32879 v44917 v41242 v45430 v39479 v45327 v46389 v46423"

/-- Consecutive entries of Row011From000Witnesses, part 0. -/
noncomputable def Row011From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;v19947/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMove\
    s.Pa\
    rt0001.maskMove165 v23791/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0001.maskMove186 v27952/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0001.maskMove219 v33412/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0001.maskMove232 v27952/EN.Certificate.ReplayGluingRows.Block090.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove246 v33412/EN.Certificate.ReplayGluingRows.Bloc\
    k090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 v41121/EN.Certificate.ReplayGluingR\
    ows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 v41907/EN.Certificate.Repla\
    yGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove288 v23791/EN.Certifica\
    te.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove310 v44819/EN.C\
    ertificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove332 v33\
    412/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMov\
    e369 v45158/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002\
    .maskMove382 v33412/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0003.maskMove399 v45158/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0003.maskMove414 v41907/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0003.maskMove430 v46393/EN.Certificate.ReplayGluingRows.Block090.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0003.maskMove459;v19948/EN.Certificate.ReplayGluingRows.Block090.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove164 v23792/EN.Certificate.ReplayGluingRows.Bl\
    ock090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove187 v27953/EN.Certificate.ReplayGluin\
    gRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove218 v33413/EN.Certificate.Rep\
    layGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove232 v27954/EN.Certifi\
    cate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove245 v33414/EN\
    .Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 v\
    41122/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskM\
    ove271 v41908/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    02.maskMove289 v23793/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0002.maskMove311 v44814/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0002.maskMove333 v33415/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0002.maskMove369 v45151/EN.Certificate.ReplayGluingRows.Block090.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v33418/EN.Certificate.ReplayGluingRows.Block090\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove399 v45159/EN.Certificate.ReplayGluingRows.\
    Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove413 v41912/EN.Certificate.ReplayGlu\
    ingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove431 v46392/EN.Certificate.R\
    eplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove462;v19948/EN.Certi\
    ficate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove166 v23793/\
    EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove18\
    8 v27954/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove219 v33418/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove232 v27953/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove246 v33415/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove256 v41122/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove273 v41912/EN.Certificate.ReplayGluingRows.Block090.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove288 v23792/EN.Certificate.ReplayGluingRows.Block\
    090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove312 v44814/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove336 v33414/EN.Certificate.Replay\
    GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove369 v45159/EN.Certificat\
    e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v33413/EN.Ce\
    rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove399 v451\
    51/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    414 v41908/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove431 v46392/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove460;v10291/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove60 v13489/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove118 v13487/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0001.maskMove152 v14624/EN.Certificate.ReplayGluingRows.Block090.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove156;v19102/EN.Certificate.ReplayGluingRows.Bloc\
    k090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove167 v22968/EN.Certificate.ReplayGluingR\
    ows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove189 v27939/EN.Certificate.Repla\
    yGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove220 v29365/EN.Certifica\
    te.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove233 v26174/EN.C\
    ertificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove247 v27\
    024/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMov\
    e257 v33400/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002\
    .maskMove274 v33958/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0002.maskMove292 v32599/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0002.maskMove313 v38313/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0002.maskMove337 v41128/EN.Certificate.ReplayGluingRows.Block090.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0002.maskMove371 v41250/EN.Certificate.ReplayGluingRows.Block090.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove384 v37067/EN.Certificate.ReplayGluingRows.Bl\
    ock090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove400 v38855/EN.Certificate.ReplayGluin\
    gRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove415 v41922/EN.Certificate.Rep\
    layGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove438 v41963/EN.Certifi\
    cate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove463;v10357/EN\
    .Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove60 v1\
    3525/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve119 v13521/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove153 v14636/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove158;v19098/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove167 v22965/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove189 v27934/EN.Certificate.ReplayGluingRows.Block090.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove220 v29358/EN.Certificate.ReplayGluingRows.Block090.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove233 v26171/EN.Certificate.ReplayGluingRows.B\
    lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove247 v27021/EN.Certificate.ReplayGlui\
    ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove257 v33395/EN.Certificate.Re\
    playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v33954/EN.Certif\
    icate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove292 v32614/E\
    N.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove313 \
    v38308/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move337 v41135/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove370 v41249/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove384 v37061/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove400 v38850/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove415 v41919/EN.Certificate.ReplayGluingRows.Block090.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove435 v41973/EN.Certificate.ReplayGluingRows.Block09\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove463;v10364/EN.Certificate.ReplayGluingRows\
    .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove59 v13471/EN.Certificate.ReplayGlu\
    ingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove119 v13554/EN.Certificate.R\
    eplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove153 v14620/EN.Certi\
    ficate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove157;v19099/\
    EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove16\
    7 v22956/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove189 v27935/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove220 v29348/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove233 v26162/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove247 v27015/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove257 v33376/EN.Certificate.ReplayGluingRows.Block090.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v33934/EN.Certificate.ReplayGluingRows.Block\
    090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove292 v32619/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove313 v38299/EN.Certificate.Replay\
    GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v41138/EN.Certificat\
    e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove373 v41231/EN.Ce\
    rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove384 v370\
    62/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    400 v38840/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove415 v41917/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove436 v41956/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove463;v19101/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove167 v22967/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove189 v27936/EN.Certificate.ReplayGluingRows.Block090.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove220 v29360/EN.Certificate.ReplayGluingRows.Blo\
    ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove233 v26173/EN.Certificate.ReplayGluing\
    Rows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove247 v27023/EN.Certificate.Repl\
    ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove257 v33396/EN.Certific\
    ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v33955/EN.\
    Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove292 v3\
    2618/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve313 v38309/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove337 v41136/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove370 v41244/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove384 v37063/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove400 v38851/EN.Certificate.ReplayGluingRows.Block090.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove415 v41920/EN.Certificate.ReplayGluingRows.Block090.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove436 v41970/EN.Certificate.ReplayGluingRows.B\
    lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove463;v10363/EN.Certificate.ReplayGlui\
    ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove60 v13558/EN.Certificate.Rep\
    layGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove119 v13467/EN.Certifi\
    cate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove153 v14617/EN\
    .Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove158;v\
    19105/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
    ove167 v22972/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove189 v27943/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0001.maskMove220 v29367/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0001.maskMove233 v26177/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove247 v27026/EN.Certificate.ReplayGluingRows.Block090.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0002.maskMove257 v33402/EN.Certificate.ReplayGluingRows.Block090\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v33960/EN.Certificate.ReplayGluingRows.\
    Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove292 v32615/EN.Certificate.ReplayGlu\
    ingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove313 v38314/EN.Certificate.R\
    eplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v41139/EN.Certi\
    ficate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove370 v41251/\
    EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove38\
    4 v37069/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove400 v38856/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove415 v41923/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove440 v41965/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove464;v20139/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove169 v23780/EN.Certificate.ReplayGluingRows.Block090.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove191 v28538/EN.Certificate.ReplayGluingRows.Block\
    090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove222 v32857/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v29102/EN.Certificate.Replay\
    GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v33390/EN.Certificat\
    e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove259 v40966/EN.Ce\
    rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v412\
    27/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    294 v31315/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove315 v44811/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove342 v38293/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove374 v44902/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove385 v38879/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove403 v45144/EN.Certificate.ReplayGluingRows.Block090.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove417 v45156/EN.Certificate.ReplayGluingRows.Blo\
    ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove441 v45453/EN.Certificate.ReplayGluing\
    Rows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove465"

/-- Consecutive entries of Row011From000Witnesses, part 1. -/
noncomputable def Row011From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v20135/EN.Certificate.Repl\
    ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove168 v23776/EN.Certific\
    ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove190 v28533/EN.\
    Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove222 v3\
    2852/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve234 v29109/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove248 v33385/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove259 v40961/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove275 v41219/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove294 v31310/EN.Certificate.ReplayGluingRows.Block090.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v44804/EN.Certificate.ReplayGluingRows.Block090.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove341 v38287/EN.Certificate.ReplayGluingRows.B\
    lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove374 v44893/EN.Certificate.ReplayGlui\
    ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove385 v38875/EN.Certificate.Re\
    playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove403 v45140/EN.Certif\
    icate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove417 v45150/E\
    N.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove441 \
    v45450/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move465;v20136/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove168 v23777/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove190 v28535/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove222 v32853/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove234 v29110/EN.Certificate.ReplayGluingRows.Block090.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v33375/EN.Certificate.ReplayGluingRows.Block09\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove259 v40955/EN.Certificate.ReplayGluingRows\
    .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v41189/EN.Certificate.ReplayGl\
    uingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v31314/EN.Certificate.\
    ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v44806/EN.Cert\
    ificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove341 v38290\
    /EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove37\
    4 v44896/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove385 v38885/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove403 v45131/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove418 v45154/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove441 v45434/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove465;v20137/EN.Certificate.ReplayGluingRows.Block090.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove169 v23778/EN.Certificate.ReplayGluingRows.Block\
    090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove191 v28534/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove222 v32854/EN.Certificate.Replay\
    GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v29112/EN.Certificat\
    e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v33387/EN.Ce\
    rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove259 v409\
    63/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    275 v41210/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove294 v31313/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove315 v44805/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove339 v38288/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove374 v44894/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove385 v38884/EN.Certificate.ReplayGluingRows.Block090.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove403 v45141/EN.Certificate.ReplayGluingRows.Blo\
    ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove418 v45153/EN.Certificate.ReplayGluing\
    Rows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove441 v45445/EN.Certificate.Repl\
    ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove465;v20141/EN.Certific\
    ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove168 v23783/EN.\
    Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove190 v2\
    8541/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve222 v32862/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove234 v29113/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove248 v33392/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove259 v40969/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove275 v41225/EN.Certificate.ReplayGluingRows.Block090.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v31312/EN.Certificate.ReplayGluingRows.Block090.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v44810/EN.Certificate.ReplayGluingRows.B\
    lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove341 v38292/EN.Certificate.ReplayGlui\
    ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove374 v44901/EN.Certificate.Re\
    playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove385 v38876/EN.Certif\
    icate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove403 v45148/E\
    N.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove417 \
    v45152/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move441 v45451/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove465;v20466/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove170 v23960/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove193 v29993/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove224 v34042/EN.Certificate.ReplayGluingRows.Block090.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v29351/EN.Certificate.ReplayGluingRows.Block09\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove249 v33937/EN.Certificate.ReplayGluingRows\
    .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove260 v41201/EN.Certificate.ReplayGl\
    uingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove277 v41941/EN.Certificate.\
    ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 v32865/EN.Cert\
    ificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove316 v44908\
    /EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove34\
    4 v41212/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove375 v45424/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove388 v39451/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove404 v45313/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove419 v46377/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove446 v46413/EN.Certificate.ReplayGluingRows.Block090.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove467;v20480/EN.Certificate.ReplayGluingRows.Block\
    090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove171 v23968/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove196 v29994/EN.Certificate.Replay\
    GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove224 v34043/EN.Certificat\
    e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v29378/EN.Ce\
    rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove249 v339\
    49/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    261 v41203/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove277 v41946/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove295 v32856/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove317 v44899/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove345 v41191/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove375 v45422/EN.Certificate.ReplayGluingRows.Block090.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove388 v39461/EN.Certificate.ReplayGluingRows.Blo\
    ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove404 v45323/EN.Certificate.ReplayGluing\
    Rows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove420 v46368/EN.Certificate.Repl\
    ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove443 v46444/EN.Certific\
    ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove467;v20486/EN.\
    Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove170 v2\
    3965/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve195 v29988/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove224 v34038/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove236 v29385/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove249 v33944/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove261 v41198/EN.Certificate.ReplayGluingRows.Block090.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove277 v41939/EN.Certificate.ReplayGluingRows.Block090.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 v32878/EN.Certificate.ReplayGluingRows.B\
    lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove316 v44913/EN.Certificate.ReplayGlui\
    ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove346 v41236/EN.Certificate.Re\
    playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove375 v45420/EN.Certif\
    icate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove388 v39478/E\
    N.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove404 \
    v45320/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move420 v46388/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove445 v46442/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove467;v20487/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove170 v23957/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove195 v29989/EN.Certificate.ReplayGluingRows.Block090.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove224 v34027/EN.Certificate.ReplayGluingRows.Block09\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v29386/EN.Certificate.ReplayGluingRows\
    .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove249 v33933/EN.Certificate.ReplayGl\
    uingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove261 v41187/EN.Certificate.\
    ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove277 v41926/EN.Cert\
    ificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 v32882\
    /EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove31\
    6 v44906/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove346 v41237/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove375 v45410/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove389 v39482/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove404 v45310/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove420 v46367/EN.Certificate.ReplayGluingRows.Block090.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove445 v46401/EN.Certificate.ReplayGluingRows.Block\
    090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove467;v20488/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove171 v23966/EN.Certificate.Replay\
    GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove196 v29990/EN.Certificat\
    e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove224 v34039/EN.Ce\
    rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v293\
    88/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    249 v33946/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove261 v41199/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove277 v41933/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove295 v32881/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove317 v44895/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove347 v41229/EN.Certificate.ReplayGluingRows.Block090.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove375 v45409/EN.Certificate.ReplayGluingRows.Blo\
    ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove388 v39483/EN.Certificate.ReplayGluing\
    Rows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove404 v45321/EN.Certificate.Repl\
    ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove420 v46374/EN.Certific\
    ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove445 v46428/EN.\
    Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove467;v2\
    0489/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve170 v23970/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove195 v29998/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove224 v34048/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove236 v29389/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove249 v33951/EN.Certificate.ReplayGluingRows.Block090.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove261 v41205/EN.Certificate.ReplayGluingRows.Block090.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove277 v41943/EN.Certificate.ReplayGluingRows.B\
    lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 v32879/EN.Certificate.ReplayGlui\
    ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove316 v44917/EN.Certificate.Re\
    playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove346 v41242/EN.Certif\
    icate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove375 v45430/E\
    N.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove388 \
    v39479/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move404 v45327/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove420 v46389/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove445 v46423/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove467"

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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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

end EN.Certificate.ReplayGluingRows.Block090.Rows008From000
end
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block090 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block090



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block090.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block090.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The serialized patterns and relabeling witnesses for the flag-pair cells. -/
def gluingRows : Array (Array (List PatternKey × List (ℕ × ReplayPermutation))) := #[
  EN.Certificate.ReplayGluingRows.Block090.Rows000From000.Row000From000,
  EN.Certificate.ReplayGluingRows.Block090.Rows000From000.Row001From000,
  EN.Certificate.ReplayGluingRows.Block090.Rows000From000.Row002From000,
  EN.Certificate.ReplayGluingRows.Block090.Rows000From000.Row003From000,
  EN.Certificate.ReplayGluingRows.Block090.Rows000From000.Row004From000,
  EN.Certificate.ReplayGluingRows.Block090.Rows000From000.Row005From000,
  EN.Certificate.ReplayGluingRows.Block090.Rows000From000.Row006From000,
  EN.Certificate.ReplayGluingRows.Block090.Rows000From000.Row007From000,
  EN.Certificate.ReplayGluingRows.Block090.Rows008From000.Row008From000,
  EN.Certificate.ReplayGluingRows.Block090.Rows008From000.Row009From000,
  EN.Certificate.ReplayGluingRows.Block090.Rows008From000.Row010From000,
  EN.Certificate.ReplayGluingRows.Block090.Rows008From000.Row011From000,
  EN.Certificate.ReplayGluingRows.Block090.Rows008From000.Row012From000,
  EN.Certificate.ReplayGluingRows.Block090.Rows008From000.Row013From000,
  EN.Certificate.ReplayGluingRows.Block090.Rows008From000.Row014From000,
  EN.Certificate.ReplayGluingRows.Block090.Rows008From000.Row015From000,
  EN.Certificate.ReplayGluingRows.Block090.Rows016From000.Row016From000,
  EN.Certificate.ReplayGluingRows.Block090.Rows016From000.Row017From000,
  EN.Certificate.ReplayGluingRows.Block090.Rows016From000.Row018From000,
  EN.Certificate.ReplayGluingRows.Block090.Rows016From000.Row019From000,
  EN.Certificate.ReplayGluingRows.Block090.Rows016From000.Row020From000,
  EN.Certificate.ReplayGluingRows.Block090.Rows016From000.Row021From000,
  EN.Certificate.ReplayGluingRows.Block090.Rows016From000.Row022From000,
  EN.Certificate.ReplayGluingRows.Block090.Rows016From000.Row023From000,
  EN.Certificate.ReplayGluingRows.Block090.Rows024From000.Row024From000,
  EN.Certificate.ReplayGluingRows.Block090.Rows024From000.Row025From000,
  EN.Certificate.ReplayGluingRows.Block090.Rows024From000.Row026From000,
  EN.Certificate.ReplayGluingRows.Block090.Rows024From000.Row027From000,
  EN.Certificate.ReplayGluingRows.Block090.Rows024From000.Row028From000,
  EN.Certificate.ReplayGluingRows.Block090.Rows024From000.Row029From000,
  EN.Certificate.ReplayGluingRows.Block090.Rows024From000.Row030From000,
  EN.Certificate.ReplayGluingRows.Block090.Rows024From000.Row031From000,
  EN.Certificate.ReplayGluingRows.Block090.Rows032From000.Row032From000,
  EN.Certificate.ReplayGluingRows.Block090.Rows032From000.Row033From000
]

/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
  (((gluingRows[i.val]?.getD #[])[j.val]?.getD ([], [])).1)

theorem cellsOK (i j : Fin block.flags.size) (hupper : i ≤ j) :
    ∃ F G, decodeFlag root block.flags[i.val] = some F ∧
      decodeFlag root block.flags[j.val] = some G ∧
      RootedFlag.replayGluing F G = some (keys i j) := by
  fin_cases i
  · exact EN.Certificate.ReplayGluingRows.Block090.Rows000From000.Row000From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block090.Rows000From000.Row001From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block090.Rows000From000.Row002From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block090.Rows000From000.Row003From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block090.Rows000From000.Row004From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block090.Rows000From000.Row005From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block090.Rows000From000.Row006From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block090.Rows000From000.Row007From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block090.Rows008From000.Row008From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block090.Rows008From000.Row009From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block090.Rows008From000.Row010From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block090.Rows008From000.Row011From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block090.Rows008From000.Row012From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block090.Rows008From000.Row013From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block090.Rows008From000.Row014From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block090.Rows008From000.Row015From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block090.Rows016From000.Row016From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block090.Rows016From000.Row017From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block090.Rows016From000.Row018From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block090.Rows016From000.Row019From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block090.Rows016From000.Row020From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block090.Rows016From000.Row021From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block090.Rows016From000.Row022From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block090.Rows016From000.Row023From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block090.Rows024From000.Row024From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block090.Rows024From000.Row025From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block090.Rows024From000.Row026From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block090.Rows024From000.Row027From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block090.Rows024From000.Row028From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block090.Rows024From000.Row029From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block090.Rows024From000.Row030From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block090.Rows024From000.Row031From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block090.Rows032From000.Row032From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block090.Rows032From000.Row033From000OK j hupper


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
    EN.Certificate.ReplaySquareRows.Block090.matrixQ (reflectUpperKeys keys)

theorem table_nonneg {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate table (fun K => tK K H w D) :=
  replayBlock_nonneg_upper H w D block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block090.matrixQ_eq
    (fun i j hij _ => keys_eq i j hij) weightsOK hD hmax hw

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := replayBlockTerms EN.Certificate.ReplaySquareRows.Block090.matrixQ
    (reflectUpperKeys keys)

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ block.flags.size) : ReplayTerms :=
  replayBlockTermsSlice EN.Certificate.ReplaySquareRows.Block090.matrixQ (reflectUpperKeys keys)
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


end EN.Certificate.ReplayVerifiedBlock.Block090
end
end
