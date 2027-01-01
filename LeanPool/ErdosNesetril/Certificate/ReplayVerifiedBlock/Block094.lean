/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.RowLiteral
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block089.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Targets
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingTemplateBridge
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P026
public import LeanPool.ErdosNesetril.Replay.Keys.P027
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P059
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block091Matrix
public import LeanPool.ErdosNesetril.Replay.Batches.GluingBlock094.B0001
public import LeanPool.ErdosNesetril.Replay.Batches.GluingBlock094.B0002

/-! Check gluing witnesses and assemble the verified table for block 094. -/

@[expose] public section

/- ENReplay.Batches.GluingBlock094.B0000 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block094.Rows000From000

open EN.Certificate.ReplayGluingRows.Block094
    EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 000 starting at column 000. -/
noncomputable def Row000From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    "v01430 v02260;v01388 v02181;v01351 v02128;v02526 v02738;v02539 v02751;v02539 v02675;v0269\
      6 v03000;v02751 v03076;v02607 v02903;v02751 v02979;v05532 v05733 v07736 v07936;v02766 v0\
      2994;v05609 v05766 v07768 v07968;v05637 v05790 v07808 v08008;v09607 v10037 v12573 v12717\
      \x3bv09593 v10016 v12582 v12728;v09527 v09841 v12538 v12632;v09586 v09967 v12578 v12724;\
      v09560 v09932 v12559 v12696;v07588 v07775 v10347 v10600;v07616 v07854 v10406 v10698;v076\
      16 v07854 v10392 v10691;v07616 v07815 v10333 v10558;v07616 v07815 v10300 v10509;v09785 v\
      10962 v09960 v11053;v09774 v10967 v10016 v11058;v09754 v10949 v09883 v11026;v09796 v1096\
      7 v10023 v11058;v09774 v10949 v09925 v11026;v10366 v11108 v13559 v13926;v10380 v11250 v1\
      3611 v14045;v10333 v11236 v13592 v14018;v10300 v11223 v13512 v13999;v10406 v11189 v1359\
      2 v13958"

/-- The serialization and relabeling witnesses for row 000 from column 000. -/
noncomputable def Row000From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    "v01430/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move0 v02260/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove19;v01388/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove0 v02181/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove19;v01351/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove1 v02128/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove20;v02526/EN.Certificate.ReplayGluingRows.Block094.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove3 v02738/EN.Certificate.ReplayGluingRows.Block094.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove22;v02539/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove3 v02751/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove22;v02539/EN.Certificate.ReplayG\
    luingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove7 v02675/EN.Certificate.R\
    eplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove21;v02696/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove10 v03000/EN\
    .Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove23;v0\
    2751/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve9 v03076/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove23;v02607/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove9 v02903/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove23;v02751/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove10 v02979/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0000.maskMove24;v05532/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0000.maskMove35 v05733/EN.Certificate.ReplayGluingRows.Block094.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove80 v07736/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove114 v07936/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove156;v02766/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove10 v02994/EN.Certifica\
    te.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove24;v05609/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove35 v0576\
    6/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove8\
    1 v07768/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove114 v07968/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove156;v05637/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove35 v05790/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove81 v07808/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove115 v08008/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove157;v09607/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove36 v10037/EN.Certificate.ReplayGluingRows.\
    Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove82 v12573/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove119 v12717/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove159;v09593/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove36 v10016/EN\
    .Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove82 v1\
    2582/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve116 v12728/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove159;v09527/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove37 v09841/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove82 v12538/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove117 v12632/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove158;v09586/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove37 v09967/EN.Certificate.ReplayGluingRows.Bloc\
    k094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove82 v12578/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove117 v12724/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove158;v09560/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove37 v09932/EN.Cer\
    tificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove82 v12559\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove11\
    8 v12696/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove158;v07588/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove40 v07775/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove83 v10347/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove120 v10600/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove160;v07616/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove38 v07854/EN.Certificate.ReplayGluingRows.Block094\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove83 v10406/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove120 v10698/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove160;v07616/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove39 v07854/EN.Certifi\
    cate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v10392/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove120 v1\
    0691/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve160;v07616/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove40 v07815/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove83 v10333/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove121 v10558/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove160;v07616/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove41 v07815/EN.Certificate.ReplayGluingRows.Block094.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v10300/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove121 v10509/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove160;v09785/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove44 v10962/EN.Certificate\
    .ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove89 v09960/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove122 v11053\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove16\
    1;v09774/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove42 v10967/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove85 v10016/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove122 v11058/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove161;v09754/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove45 v10949/EN.Certificate.ReplayGluingRows.Block094.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove90 v09883/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove122 v11026/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove162;v09796/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove45 v10967/EN.Certificate.Rep\
    layGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove87 v10023/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove122 v11058/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove163;v0\
    9774/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve45 v10949/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove91 v09925/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove122 v11026/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove164;v10366/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove46 v11108/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove92 v13559/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove124 v13926/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove165;v10380/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove46 v11250/EN.Certificate.ReplayG\
    luingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove92 v13611/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove123 v14045/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove165;v10333\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove4\
    6 v11236/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove92 v13592/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove123 v14018/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0001.maskMove165;v10300/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove46 v11223/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove93 v13512/EN.Certificate.ReplayGluingRows.Block094.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove123 v13999/EN.Certificate.ReplayGluingRows.Block094\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove166;v10406/EN.Certificate.ReplayGluingRows.\
    Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove46 v11189/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove92 v13592/EN.Certificate.Rep\
    layGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove124 v13958/EN.Certifi\
    cate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove165"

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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template0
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template0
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template0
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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
    3055;v02586 v02882;v02738 v03000;v05525 v05726 v07743 v07943;v02745 v03015;v05602 v05773 v0777\
    5 v07975;v05630 v05790 v07815 v08015;v09586 v10023 v12578 v12742;v09574 v10009 v12566 v12735;v\
    09520 v09834 v12528 v12621;v09581 v09960 v12573 v12717;v09553 v09925 v12559 v12689;v07581 v077\
    68 v10333 v10614;v07594 v07841 v10399 v10719;v07601 v07848 v10380 v10712;v07607 v07801 v10347 \
    v10572;v07612 v07808 v10300 v10523;v09770 v10967 v09967 v11058;v09758 v10956 v10030 v11065;v09\
    747 v10939 v09890 v11033;v09785 v10962 v10037 v11071;v09781 v10949 v09932 v11040;v10319 v1110\
    2 v13538 v13914;v10326 v11236 v13578 v14018;v10307 v11230 v13566 v14006;v10281 v11209 v13472 v\
    13978;v10347 v11183 v13573 v13946"

/-- The serialization and relabeling witnesses for row 001 from column 000. -/
noncomputable def Row001From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";v01372/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mas\
    kMove0 v02149/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove19;v01309/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove1 v02065/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove20;v02539/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove2 v02751/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove21;v02513/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove5 v02772/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove22;v02526/EN.Certificate.ReplayGluingRows.Bl\
    ock094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove5 v02696/EN.Certificate.ReplayGluingR\
    ows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove21;v02675/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove10 v02979/EN.Certificate\
    .ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove23;v02717/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove9 v03055/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove23;v\
    02586/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove9 v02882/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove23;v02738/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove9 v03000/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove24;v05525/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove35 v05726/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove80 v07743/EN.Certificate.ReplayGluingRows.Block094.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove114 v07943/EN.Certificate.ReplayGluingRows.Block094\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove156;v02745/EN.Certificate.ReplayGluingRows.\
    Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove9 v03015/EN.Certificate.ReplayGluin\
    gRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove24;v05602/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove35 v05773/EN.Certifica\
    te.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove81 v07775/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove114 v079\
    75/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    156;v05630/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove35 v05790/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove80 v07815/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove115 v08015/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove157;v09586/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove36 v10023/EN.Certificate.ReplayGluingRows.Block094.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove82 v12578/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v12742/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove158;v09574/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove36 v10009/EN.Certificate.R\
    eplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove82 v12566/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v12735/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove158;\
    v09520/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move36 v09834/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove82 v12528/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove116 v12621/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove158;v09581/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove36 v09960/EN.Certificate.ReplayGluingRows.Block094.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove82 v12573/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove117 v12717/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove158;v09553/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove37 v09925/EN.Certificate.Repla\
    yGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove82 v12559/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove117 v12689/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove158;v075\
    81/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    40 v07768/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove83 v10333/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove120 v10614/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove160;v07594/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove38 v07841/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove83 v10399/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove120 v10719/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove160;v07601/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove38 v07848/EN.Certificate.ReplayGlu\
    ingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove83 v10380/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove120 v10712/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove160;v07607/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove38 v\
    07801/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove83 v10347/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove121 v10572/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove160;v07612/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove38 v07808/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove84 v10300/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove120 v10523/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove160;v09770/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove44 v10967/EN.Certificate.ReplayGluingR\
    ows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove86 v09967/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove122 v11058/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove162;v09758/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove42 v1095\
    6/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove8\
    5 v10030/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove122 v11065/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove161;v09747/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove42 v10939/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove86 v09890/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove122 v11033/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove162;v09785/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove42 v10962/EN.Certificate.ReplayGluingRows.\
    Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove85 v10037/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove122 v11071/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove161;v09781/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove45 v10949/EN\
    .Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove88 v0\
    9932/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve122 v11040/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove164;v10319/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove46 v11102/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove92 v13538/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove124 v13914/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove165;v10326/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove46 v11236/EN.Certificate.ReplayGluingRows.Bloc\
    k094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove93 v13578/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove123 v14018/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove166;v10307/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove46 v11230/EN.Cer\
    tificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove92 v13566\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove12\
    3 v14006/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove165;v10281/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove46 v11209/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove93 v13472/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove123 v13978/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove166;v10347/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove46 v11183/EN.Certificate.ReplayGluingRows.Block094\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove92 v13573/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove123 v13946/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove165"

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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template0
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template0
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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

end EN.Certificate.ReplayGluingRows.Block094.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block094.Rows000From000

open EN.Certificate.ReplayGluingRows.Block094
    EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 002 starting at column 000. -/
noncomputable def Row002From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;v01293 v02049;v02539 v02675;v02526 v02696;v02539 v02662;v02662 v02958;v02641 v03034;v02565 v\
    02861;v02675 v02958;v05518 v05719 v07730 v07930;v02685 v02973;v05595 v05759 v07762 v07962;v056\
    23 v05785 v07794 v07994;v09560 v10002 v12559 v12689;v09541 v09988 v12549 v12703;v09513 v09827 \
    v12521 v12614;v09553 v09953 v12559 v12696;v09548 v09918 v12556 v12685;v07577 v07762 v10319 v10\
    586;v07570 v07828 v10366 v10649;v07570 v07828 v10359 v10642;v07581 v07794 v10319 v10544;v0758\
    1 v07794 v10288 v10495;v09781 v10949 v09953 v11026;v09765 v10939 v09995 v11033;v09747 v10933 v\
    09876 v11015;v09774 v10949 v10002 v11040;v09770 v10946 v09918 v11021;v10319 v11095 v13533 v139\
    07;v10340 v11223 v13545 v13999;v10314 v11209 v13526 v13978;v10281 v11203 v13465 v13972;v10333 \
    v11176 v13538 v13939"

/-- The serialization and relabeling witnesses for row 002 from column 000. -/
noncomputable def Row002From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;v01293/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove0 v02049/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    000.maskMove19;v02539/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0000.maskMove6 v02675/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove22;v02526/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove4 v02696/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove22;v02539/EN.Certificate.ReplayGluingRows.Block094.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove8 v02662/EN.Certificate.ReplayGluingRows.Block094\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove22;v02662/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove9 v02958/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove23;v02641/EN.Certificate.Repla\
    yGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove9 v03034/EN.Certificate\
    .ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove23;v02565/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove9 v02861/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove23;v\
    02675/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove9 v02958/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove24;v05518/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove35 v05719/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove80 v07730/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove114 v07930/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove156;v02685/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove9 v02973/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove24;v05595/EN.Certificate.ReplayGluingRows.\
    Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove35 v05759/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove81 v07762/EN.Certificate.Rep\
    layGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove114 v07962/EN.Certifi\
    cate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove156;v05623/EN\
    .Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove35 v0\
    5785/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve80 v07794/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove115 v07994/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove157;v09560/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove36 v10002/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove82 v12559/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove119 v12689/EN.Certificate.ReplayGluingRows.Block094.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove159;v09541/EN.Certificate.ReplayGluingRows.Bloc\
    k094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove36 v09988/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove82 v12549/EN.Certificate.ReplayG\
    luingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v12703/EN.Certificate\
    .ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove159;v09513/EN.Cer\
    tificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove36 v09827\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove8\
    2 v12521/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove116 v12614/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove158;v09553/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove36 v09953/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove82 v12559/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove116 v12696/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove159;v09548/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove36 v09918/EN.Certificate.ReplayGluingRows.\
    Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove82 v12556/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove117 v12685/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove158;v07577/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove38 v07762/EN\
    .Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove83 v1\
    0319/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve120 v10586/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove160;v07570/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove38 v07828/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove83 v10366/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove120 v10649/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove160;v07570/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove39 v07828/EN.Certificate.ReplayGluingRows.Bloc\
    k094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v10359/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove120 v10642/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove160;v07581/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove38 v07794/EN.Cer\
    tificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove83 v10319\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove12\
    1 v10544/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove160;v07581/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove39 v07794/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove84 v10288/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove120 v10495/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove160;v09781/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove44 v10949/EN.Certificate.ReplayGluingRows.Block094\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove89 v09953/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove122 v11026/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove161;v09765/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove43 v10939/EN.Certifi\
    cate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove85 v09995/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove122 v1\
    1033/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve161;v09747/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove43 v10933/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove85 v09876/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove122 v11015/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove161;v09774/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove43 v10949/EN.Certificate.ReplayGluingRows.Block094.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove85 v10002/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove122 v11040/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove161;v09770/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove45 v10946/EN.Certificate\
    .ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove85 v09918/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove122 v11021\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove16\
    1;v10319/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove47 v11095/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove92 v13533/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove123 v13907/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove165;v10340/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove47 v11223/EN.Certificate.ReplayGluingRows.Block094.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove92 v13545/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove123 v13999/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove165;v10314/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove46 v11209/EN.Certificate.Rep\
    layGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove92 v13526/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove123 v13978/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove165;v1\
    0281/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve47 v11203/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove92 v13465/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove123 v13972/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove165;v10333/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove47 v11176/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove92 v13538/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove123 v13939/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove165"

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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template0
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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
      2607 v02903;v05609 v05766 v07768 v07968;v02614 v02918;v05532 v05733 v07736 v07936;v0563\
      7 v05790 v07808 v08008;v09607 v10037 v12573 v12717;v09593 v10016 v12582 v12728;v09586 v0\
      9967 v12578 v12724;v09527 v09841 v12538 v12632;v09560 v09932 v12559 v12696;v09785 v0996\
      0 v10962 v11053;v09774 v10016 v10967 v11058;v09796 v10023 v10967 v11058;v09754 v09883 v1\
      0949 v11026;v09774 v09925 v10949 v11026;v07588 v10347 v07775 v10600;v07616 v10406 v0785\
      4 v10698;v07616 v10333 v07815 v10558;v07616 v10392 v07854 v10691;v07616 v10300 v07815 v1\
      0509;v10380 v13611 v11250 v14045;v10366 v13559 v11108 v13926;v10333 v13592 v11236 v14018\
      \x3bv10406 v13592 v11189 v13958;v10300 v13512 v11223 v13999"

/-- The serialization and relabeling witnesses for row 003 from column 000. -/
noncomputable def Row003From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;v01430/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove11 v02260/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove25;v01388/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove11 v02181/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove25;v01351/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0000.maskMove12 v02128/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0000.maskMove26;v02696/EN.Certificate.ReplayGluingRows.Block094.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove14 v03000/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove27;v02751/EN.Certificate.ReplayGluingR\
    ows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove13 v03076/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove27;v02751/EN.Certificate\
    .ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove14 v02979/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove28;v02607/\
    EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove13 \
    v02903/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move27;v05609/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove48 v05766/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove95 v07768/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove125 v07968/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove167;v02614/EN.Certificate.ReplayGluingRows.Block094.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove13 v02918/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove27;v05532/EN.Certificate.ReplayGluingRows.Bloc\
    k094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove48 v05733/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove94 v07736/EN.Certificate.ReplayG\
    luingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove125 v07936/EN.Certificate\
    .ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove167;v05637/EN.Cer\
    tificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove48 v05790\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove9\
    5 v07808/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove126 v08008/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove168;v09607/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove49 v10037/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove96 v12573/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove130 v12717/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove170;v09593/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove49 v10016/EN.Certificate.ReplayGluingRows.\
    Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove96 v12582/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove127 v12728/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove170;v09586/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove50 v09967/EN\
    .Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove96 v1\
    2578/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve128 v12724/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove169;v09527/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove50 v09841/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove96 v12538/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove128 v12632/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove169;v09560/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove50 v09932/EN.Certificate.ReplayGluingRows.Bloc\
    k094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove96 v12559/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove129 v12696/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove169;v09785/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove59 v09960/EN.Cer\
    tificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove103 v1096\
    2/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove1\
    43 v11053/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove180;v09774/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove57 v10016/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove103 v10967/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove143 v11058/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove180;v09796/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove59 v10023/EN.Certificate.ReplayGluingRows.Block0\
    94.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove103 v10967/EN.Certificate.ReplayGluingRow\
    s.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove145 v11058/EN.Certificate.ReplayG\
    luingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove182;v09754/EN.Certificate\
    .ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove60 v09883/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove103 v10949\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove14\
    4 v11026/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove181;v09774/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove60 v09925/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove103 v10949/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove146 v11026/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove183;v07588/EN.Certificate.ReplayGluingRows.Block094.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove63 v10347/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove104 v07775/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove147 v10600/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove184;v07616/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove61 v10406/EN.Certi\
    ficate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove104 v07854/\
    EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove14\
    7 v10698/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove184;v07616/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove63 v10333/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove105 v07815/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove147 v10558/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove184;v07616/EN.Certificate.ReplayGluingRows.Block094.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove62 v10392/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove104 v07854/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove148 v10691/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove184;v07616/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove64 v10300/EN.Certi\
    ficate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove105 v07815/\
    EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove14\
    8 v10509/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove184;v10380/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove65 v13611/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove106 v11250/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove149 v14045/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove185;v10366/EN.Certificate.ReplayGluingRows.Block094.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove65 v13559/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove107 v11108/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove149 v13926/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove185;v10333/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove65 v13592/EN.Certi\
    ficate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove106 v11236/\
    EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove14\
    9 v14018/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove185;v10406/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove65 v13592/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove107 v11189/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove149 v13958/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove185;v10300/EN.Certificate.ReplayGluingRows.Block094.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove65 v13512/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove106 v11223/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove150 v13999/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove186"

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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template9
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template9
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template9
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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

end EN.Certificate.ReplayGluingRows.Block094.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block094.Rows000From000

open EN.Certificate.ReplayGluingRows.Block094
    EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 004 starting at column 000. -/
noncomputable def Row004From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;v01372 v02149;v01309 v02065;v02675 v02979;v02717 v03055;v02738 v03000;v02586 v02882;v0560\
    2 v05773 v07775 v07975;v02596 v02897;v05525 v05726 v07743 v07943;v05630 v05790 v07815 v08015;v\
    09586 v10023 v12578 v12742;v09574 v10009 v12566 v12735;v09581 v09960 v12573 v12717;v09520 v098\
    34 v12528 v12621;v09553 v09925 v12559 v12689;v09770 v09967 v10967 v11058;v09758 v10030 v10956 \
    v11065;v09785 v10037 v10962 v11071;v09747 v09890 v10939 v11033;v09781 v09932 v10949 v11040;v07\
    581 v10333 v07768 v10614;v07594 v10399 v07841 v10719;v07607 v10347 v07801 v10572;v07601 v1038\
    0 v07848 v10712;v07612 v10300 v07808 v10523;v10326 v13578 v11236 v14018;v10319 v13538 v11102 v\
    13914;v10307 v13566 v11230 v14006;v10347 v13573 v11183 v13946;v10281 v13472 v11209 v13978"

/-- The serialization and relabeling witnesses for row 004 from column 000. -/
noncomputable def Row004From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;v01372/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part\
      0000.maskMove11 v02149/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
      askMoves.Part0000.maskMove25;v01309/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb\
      657caa4c1b7.MaskMoves.Part0000.maskMove12 v02065/EN.Certificate.ReplayGluingRows.Block09\
      4.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove26;v02675/EN.Certificate.ReplayGluin\
      gRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove14 v02979/EN.Certificat\
      e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove27;v02717/\
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
      ove13 v03055/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
      art0000.maskMove27;v02738/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b\
      7.MaskMoves.Part0000.maskMove13 v03000/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0000.maskMove28;v02586/EN.Certificate.ReplayGluingRows.Bloc\
      k094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove13 v02882/EN.Certificate.ReplayGl\
      uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove27;v05602/EN.Certifi\
      cate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove48 v057\
      73/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
      skMove95 v07775/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMove\
      s.Part0000.maskMove125 v07975/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa\
      4c1b7.MaskMoves.Part0001.maskMove167;v02596/EN.Certificate.ReplayGluingRows.Block094.Sha\
      redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove13 v02897/EN.Certificate.ReplayGluingRows\
      .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove27;v05525/EN.Certificate.Rep\
      layGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove48 v05726/EN.Ce\
      rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove9\
      4 v07743/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      000.maskMove125 v07943/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
      askMoves.Part0001.maskMove167;v05630/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
      b657caa4c1b7.MaskMoves.Part0000.maskMove48 v05790/EN.Certificate.ReplayGluingRows.Block0\
      94.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove94 v07815/EN.Certificate.ReplayGlui\
      ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove126 v08015/EN.Certific\
      ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove168;v095\
      86/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
      skMove49 v10023/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMove\
      s.Part0000.maskMove96 v12578/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0000.maskMove127 v12742/EN.Certificate.ReplayGluingRows.Block094.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove169;v09574/EN.Certificate.ReplayGluingRows\
      .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove49 v10009/EN.Certificate.Rep\
      layGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove96 v12566/EN.Ce\
      rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove12\
      7 v12735/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      001.maskMove169;v09581/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
      askMoves.Part0000.maskMove49 v09960/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb\
      657caa4c1b7.MaskMoves.Part0000.maskMove96 v12573/EN.Certificate.ReplayGluingRows.Block09\
      4.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove128 v12717/EN.Certificate.ReplayGlui\
      ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove169;v09520/EN.Certific\
      ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove49 v0983\
      4/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mas\
      kMove96 v12528/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0000.maskMove127 v12621/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0001.maskMove169;v09553/EN.Certificate.ReplayGluingRows.Block094.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove50 v09925/EN.Certificate.ReplayGluingRows.\
      Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove96 v12559/EN.Certificate.Repl\
      ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove128 v12689/EN.Ce\
      rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove16\
      9;v09770/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      000.maskMove59 v09967/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Ma\
      skMoves.Part0000.maskMove103 v10967/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb\
      657caa4c1b7.MaskMoves.Part0001.maskMove144 v11058/EN.Certificate.ReplayGluingRows.Block0\
      94.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove181;v09758/EN.Certificate.ReplayGlu\
      ingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v10030/EN.Certific\
      ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove103 v109\
      56/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
      skMove140 v11065/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
      es.Part0001.maskMove180;v09785/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0000.maskMove57 v10037/EN.Certificate.ReplayGluingRows.Block094.Sha\
      redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove103 v10962/EN.Certificate.ReplayGluingRow\
      s.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove140 v11071/EN.Certificate.R\
      eplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove180;v09747/EN\
      .Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
      e57 v09890/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0000.maskMove103 v10939/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0001.maskMove141 v11033/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0001.maskMove181;v09781/EN.Certificate.ReplayGluingRows.Blo\
      ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove60 v09932/EN.Certificate.ReplayG\
      luingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove103 v10949/EN.Certi\
      ficate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove142 v\
      11040/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001\
      .maskMove183;v07581/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mask\
      Moves.Part0000.maskMove63 v10333/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0000.maskMove104 v07768/EN.Certificate.ReplayGluingRows.Block094.\
      SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove147 v10614/EN.Certificate.ReplayGluing\
      Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove184;v07594/EN.Certificat\
      e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove61 v10399/\
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
      ove104 v07841/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.\
      Part0001.maskMove147 v10719/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c\
      1b7.MaskMoves.Part0001.maskMove184;v07607/EN.Certificate.ReplayGluingRows.Block094.Share\
      dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove61 v10347/EN.Certificate.ReplayGluingRows.B\
      lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove105 v07801/EN.Certificate.Repl\
      ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove147 v10572/EN.Ce\
      rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove18\
      4;v07601/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      000.maskMove61 v10380/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Ma\
      skMoves.Part0000.maskMove104 v07848/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb\
      657caa4c1b7.MaskMoves.Part0001.maskMove147 v10712/EN.Certificate.ReplayGluingRows.Block0\
      94.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove184;v07612/EN.Certificate.ReplayGlu\
      ingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove61 v10300/EN.Certific\
      ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove104 v078\
      08/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
      skMove148 v10523/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
      es.Part0001.maskMove184;v10326/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0000.maskMove65 v13578/EN.Certificate.ReplayGluingRows.Block094.Sha\
      redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove106 v11236/EN.Certificate.ReplayGluingRow\
      s.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove150 v14018/EN.Certificate.R\
      eplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove186;v10319/EN\
      .Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
      e65 v13538/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0000.maskMove107 v11102/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0001.maskMove149 v13914/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0001.maskMove185;v10307/EN.Certificate.ReplayGluingRows.Blo\
      ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove65 v13566/EN.Certificate.ReplayG\
      luingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove106 v11230/EN.Certi\
      ficate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove149 v\
      14006/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001\
      .maskMove185;v10347/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mask\
      Moves.Part0000.maskMove65 v13573/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0000.maskMove106 v11183/EN.Certificate.ReplayGluingRows.Block094.\
      SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove149 v13946/EN.Certificate.ReplayGluing\
      Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove185;v10281/EN.Certificat\
      e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove65 v13472/\
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
      ove106 v11209/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.\
      Part0001.maskMove150 v13978/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c\
      1b7.MaskMoves.Part0001.maskMove186"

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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template9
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template9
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
    ";;;;;v01293 v02049;v02662 v02958;v02641 v03034;v02675 v02958;v02565 v02861;v05595 v05759 \
      v07762 v07962;v02575 v02876;v05518 v05719 v07730 v07930;v05623 v05785 v07794 v07994;v095\
      60 v10002 v12559 v12689;v09541 v09988 v12549 v12703;v09553 v09953 v12559 v12696;v09513 v\
      09827 v12521 v12614;v09548 v09918 v12556 v12685;v09781 v09953 v10949 v11026;v09765 v0999\
      5 v10939 v11033;v09774 v10002 v10949 v11040;v09747 v09876 v10933 v11015;v09770 v09918 v1\
      0946 v11021;v07577 v10319 v07762 v10586;v07570 v10366 v07828 v10649;v07581 v10319 v0779\
      4 v10544;v07570 v10359 v07828 v10642;v07581 v10288 v07794 v10495;v10340 v13545 v11223 v1\
      3999;v10319 v13533 v11095 v13907;v10314 v13526 v11209 v13978;v10333 v13538 v11176 v13939\
      \x3bv10281 v13465 v11203 v13972"

/-- The serialization and relabeling witnesses for row 005 from column 000. -/
noncomputable def Row005From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;v01293/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove11 v02049/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove25;v02662/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove13 v02958/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove27;v02641/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove13 v03034/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove27;v02675/EN.Certificate.ReplayGluingRows.Block094\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove13 v02958/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove28;v02565/EN.Certificate.ReplayGluin\
    gRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove13 v02861/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove27;v05595/EN.Certifica\
    te.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove48 v05759/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove95 v0776\
    2/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove1\
    25 v07962/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove167;v02575/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove13 v02876/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove27;v05518/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove48 v05719/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove94 v07730/EN.Certificate.ReplayGluingRows.Block094.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove125 v07930/EN.Certificate.ReplayGluingRows.Block094\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove167;v05623/EN.Certificate.ReplayGluingRows.\
    Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove48 v05785/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove94 v07794/EN.Certificate.Rep\
    layGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove126 v07994/EN.Certifi\
    cate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove168;v09560/EN\
    .Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove49 v1\
    0002/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve96 v12559/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001\
    .maskMove130 v12689/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove170;v09541/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove49 v09988/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove96 v12549/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove127 v12703/EN.Certificate.ReplayGluingRows.Block094.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove170;v09553/EN.Certificate.ReplayGluingRows.Bloc\
    k094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove49 v09953/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove96 v12559/EN.Certificate.ReplayG\
    luingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove127 v12696/EN.Certificate\
    .ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove170;v09513/EN.Cer\
    tificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove49 v09827\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove9\
    6 v12521/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove127 v12614/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove169;v09548/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove49 v09918/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove96 v12556/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove128 v12685/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove169;v09781/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove59 v09953/EN.Certificate.ReplayGluingRows.\
    Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove103 v10949/EN.Certificate.ReplayGlu\
    ingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove143 v11026/EN.Certificate.R\
    eplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove180;v09765/EN.Certi\
    ficate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v09995/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove103 \
    v10939/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move140 v11033/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove180;v09774/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove58 v10002/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove103 v10949/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove140 v11040/EN.Certificate.ReplayGluingRows.Block094.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove180;v09747/EN.Certificate.ReplayGluingRows.Block094\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove58 v09876/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove103 v10933/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove140 v11015/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove180;v09770/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove60 v09918/EN\
    .Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove103 v\
    10946/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
    ove143 v11021/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove180;v07577/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0000.maskMove61 v10319/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove104 v07762/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove147 v10586/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove184;v07570/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove61 v10366/EN.Certificate.ReplayGluingRows.Bl\
    ock094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove104 v07828/EN.Certificate.ReplayGluin\
    gRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove147 v10649/EN.Certificate.Rep\
    layGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove184;v07581/EN.Certifi\
    cate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove61 v10319/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove105 v0\
    7794/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve147 v10544/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove184;v07570/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove62 v10359/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove104 v07828/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove148 v10642/EN.Certificate.ReplayGluingRows.Block094.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0001.maskMove184;v07581/EN.Certificate.ReplayGluingRows.Block094.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove62 v10288/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove104 v07794/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove148 v10495/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove184;v10340/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove66 v13545/EN.C\
    ertificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove106 v11\
    223/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMov\
    e149 v13999/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001\
    .maskMove185;v10319/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove66 v13533/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove106 v11095/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove149 v13907/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove185;v10314/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove65 v13526/EN.Certificate.ReplayGluingRows.Bloc\
    k094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove106 v11209/EN.Certificate.ReplayGluingR\
    ows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove149 v13978/EN.Certificate.Repla\
    yGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove185;v10333/EN.Certifica\
    te.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove66 v13538/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove106 v111\
    76/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    149 v13939/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove185;v10281/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove66 v13465/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove106 v11203/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0001.maskMove149 v13972/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0001.maskMove185"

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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template9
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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

end EN.Certificate.ReplayGluingRows.Block094.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block094.Rows000From000

open EN.Certificate.ReplayGluingRows.Block094
    EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 006 starting at column 000. -/
noncomputable def Row006From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;v03234 v03480;v03246 v03492;v03176 v03422;v03176 v03422;v06696 v06896 v08094 v08184;v031\
    91 v03437;v06696 v06896 v08094 v08184;v06754 v06954 v08123 v08213;v12806 v13115 v12941 v13300;\
    v12812 v13121 v12954 v13313;v12766 v13075 v12947 v13306;v12766 v13075 v12947 v13306;v12802 v13\
    111 v12935 v13294;v10347 v10600 v11183 v11408;v10392 v10691 v11189 v11414;v10406 v10698 v1118\
    9 v11414;v10300 v10509 v11176 v11401;v10333 v10558 v11176 v11401;v10347 v11183 v10600 v11408;v\
    10392 v11189 v10691 v11414;v10300 v11176 v10509 v11401;v10406 v11189 v10698 v11414;v10333 v111\
    76 v10558 v11401;v14659 v14794 v14844 v15033;v14659 v14844 v14794 v15033;v14670 v14851 v14851 \
    v15040;v14681 v14837 v14833 v15026;v14681 v14833 v14837 v15026"

/-- The serialization and relabeling witnesses for row 006 from column 000. -/
noncomputable def Row006From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;v03234/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove15 v03480/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove29;v03246/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove15 v03492/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove29;v03176/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove16 v03422/EN.Certificate.ReplayGluingRows.Block094.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove30;v03176/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove18 v03422/EN.Certificate.ReplayGluingRows.\
    Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove32;v06696/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove51 v06896/EN.Certificate.Rep\
    layGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove97 v08094/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove132 v08184/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove172;v0\
    3191/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve18 v03437/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove32;v06696/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove52 v06896/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove98 v08094/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove134 v08184/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove174;v06754/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove51 v06954/EN.Certificate.ReplayGluingRows.Block0\
    94.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove97 v08123/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove131 v08213/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove171;v12806/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove55 v13115/EN.Certi\
    ficate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove101 v12941/\
    EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove13\
    8 v13300/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove178;v12812/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove55 v13121/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove101 v12954/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove138 v13313/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove178;v12766/EN.Certificate.ReplayGluingRows.Block094.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove53 v13075/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove99 v12947/EN.Certificate.ReplayGluingRows.\
    Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove138 v13306/EN.Certificate.ReplayGlu\
    ingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove178;v12766/EN.Certificate.R\
    eplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove54 v13075/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove100 v12947/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove139 \
    v13306/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move179;v12802/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    000.maskMove53 v13111/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0000.maskMove99 v12935/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove138 v13294/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove178;v10347/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0000.maskMove67 v10600/EN.Certificate.ReplayGluingRows.Block094.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove108 v11183/EN.Certificate.ReplayGluingRows.Bl\
    ock094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove151 v11408/EN.Certificate.ReplayGluin\
    gRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove187;v10392/EN.Certificate.Rep\
    layGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove67 v10691/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove108 v11189/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove151 v1\
    1414/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve187;v10406/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove68 v10698/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove108 v11189/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove152 v11414/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove188;v10300/EN.Certificate.ReplayGluingRows.Block094.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove68 v10509/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove108 v11176/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove151 v11401/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove187;v10333/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove68 v10558/EN.Certifica\
    te.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove108 v11176/EN.C\
    ertificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove152 v11\
    401/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMov\
    e188;v10347/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove69 v11183/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove109 v10600/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove153 v11408/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove189;v10392/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove69 v11189/EN.Certificate.ReplayGluingRows.Block094.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v10691/EN.Certificate.ReplayGluingRows.Bloc\
    k094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove153 v11414/EN.Certificate.ReplayGluingR\
    ows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove189;v10300/EN.Certificate.Repla\
    yGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove70 v11176/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v10509/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove153 v114\
    01/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    189;v10406/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove70 v11189/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove110 v10698/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0001.maskMove153 v11414/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0001.maskMove190;v10333/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove70 v11176/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove110 v10558/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove153 v11401/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove190;v14659/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove71 v14794/EN.Certificate\
    .ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove111 v14844/EN.Cer\
    tificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove155 v1503\
    3/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove1\
    91;v14659/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove72 v14844/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove112 v14794/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove154 v15033/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove192;v14670/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove73 v14851/EN.Certificate.ReplayGluingRows.Block094.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove112 v14851/EN.Certificate.ReplayGluingRows.Block0\
    94.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove155 v15040/EN.Certificate.ReplayGluingRow\
    s.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove191;v14681/EN.Certificate.ReplayG\
    luingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove73 v14837/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove112 v14833/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove155 v15026\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove19\
    2;v14681/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove78 v14833/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove112 v14837/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0001.maskMove155 v15026/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove191"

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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
    ";;;;;;;v03262 v03508;v03197 v03443;v03197 v03443;v06703 v06903 v08101 v08191;v03212 v03458;v06\
    703 v06903 v08101 v08191;v06760 v06960 v08127 v08217;v12822 v13131 v12998 v13357;v12826 v1313\
    5 v13024 v13383;v12789 v13098 v13017 v13376;v12789 v13098 v13017 v13376;v12812 v13121 v12979 v\
    13338;v10326 v10607 v11236 v11461;v10373 v10705 v11243 v11468;v10380 v10712 v11250 v11475;v102\
    93 v10516 v11216 v11441;v10340 v10565 v11223 v11448;v10326 v11236 v10607 v11461;v10373 v11243 \
    v10705 v11468;v10293 v11216 v10516 v11441;v10380 v11250 v10712 v11475;v10340 v11223 v10565 v11\
    448;v14666 v14812 v14876 v15114;v14666 v14876 v14812 v15114;v14649 v14869 v14869 v15121;v1465\
    9 v14862 v14844 v15095;v14659 v14844 v14862 v15095"

/-- The serialization and relabeling witnesses for row 007 from column 000. -/
noncomputable def Row007From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;v03262/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove15 v03508/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove29;v03197/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove16 v03443/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove30;v03197/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove18 v03443/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove32;v06703/EN.Certificate.ReplayGluingRows.Block0\
    94.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove51 v06903/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove97 v08101/EN.Certificate.ReplayGlu\
    ingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove132 v08191/EN.Certificate.R\
    eplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove172;v03212/EN.Certi\
    ficate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove18 v03458/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove32;v\
    06703/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove52 v06903/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove98 v08101/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove134 v08191/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove174;v06760/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove51 v06960/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove97 v08127/EN.Certificate.ReplayGluingRows.Block094.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove136 v08217/EN.Certificate.ReplayGluingRows.Bloc\
    k094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove176;v12822/EN.Certificate.ReplayGluingR\
    ows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove53 v13131/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove99 v12998/EN.Certificate\
    .ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove138 v13357/EN.Cer\
    tificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove178;v1282\
    6/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove5\
    3 v13135/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove99 v13024/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0001.maskMove138 v13383/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0001.maskMove178;v12789/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove53 v13098/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove99 v13017/EN.Certificate.ReplayGluingRows.Block094.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove138 v13376/EN.Certificate.ReplayGluingRows.Block094\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove178;v12789/EN.Certificate.ReplayGluingRows.\
    Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove54 v13098/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove100 v13017/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove139 v13376/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove179;v12812/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove53 v\
    13121/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove99 v12979/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove138 v13338/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove178;v10326/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove67 v10607/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove108 v11236/EN.Certificate.ReplayGluingRows.Block094.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0001.maskMove151 v11461/EN.Certificate.ReplayGluingRows.Block094.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove187;v10373/EN.Certificate.ReplayGluingRows.Bl\
    ock094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove67 v10705/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove108 v11243/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove151 v11468/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove187;v10380/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove67 v10\
    712/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
    e108 v11250/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001\
    .maskMove151 v11475/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove187;v10293/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove67 v10516/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove108 v11216/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove151 v11441/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove187;v10340/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove68 v10565/EN.Certificate.ReplayGluingR\
    ows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove108 v11223/EN.Certificate.Repla\
    yGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove152 v11448/EN.Certifica\
    te.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove188;v10326/EN.C\
    ertificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove69 v112\
    36/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    109 v10607/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove153 v11461/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove189;v10373/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove69 v11243/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove109 v10705/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0001.maskMove153 v11468/EN.Certificate.ReplayGluingRows.Block094.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove189;v10293/EN.Certificate.ReplayGluingRows.Bloc\
    k094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove69 v11216/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v10516/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove153 v11441/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove189;v10380/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove69 v1125\
    0/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove1\
    09 v10712/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove153 v11475/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0001.maskMove189;v10340/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove70 v11223/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove110 v10565/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove153 v11448/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove190;v14666/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove73 v14812/EN.Certificate.ReplayGluingRow\
    s.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove111 v14876/EN.Certificate.ReplayG\
    luingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove155 v15114/EN.Certificate\
    .ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove191;v14666/EN.Cer\
    tificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove72 v14876\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove11\
    2 v14812/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove154 v15114/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove192;v14649/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove73 v14869/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove111 v14869/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove154 v15121/EN.Certificate.ReplayGluingRows.Block094.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove191;v14659/EN.Certificate.ReplayGluingRows.Block0\
    94.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove73 v14862/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove111 v14844/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove154 v15095/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove192;v14659/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove74 v14844/\
    EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove11\
    1 v14862/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove154 v15095/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove191"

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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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

end EN.Certificate.ReplayGluingRows.Block094.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block094.Rows008From000

open EN.Certificate.ReplayGluingRows.Block094
    EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 008 starting at column 000. -/
noncomputable def Row008From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;v03147 v03393;v03163 v03409;v06682 v06882 v08085 v08175;v03170 v03416;v06689 v06889 v0\
    8090 v08180;v06747 v06947 v08094 v08184;v12773 v13082 v12901 v13260;v12789 v13098 v12922 v1328\
    1;v12780 v13089 v12908 v13267;v12785 v13094 v12915 v13274;v12766 v13075 v12894 v13253;v10319 v\
    10586 v11102 v11327;v10359 v10642 v11108 v11333;v10366 v10649 v11108 v11333;v10288 v10495 v110\
    95 v11320;v10319 v10544 v11095 v11320;v10340 v11149 v10593 v11374;v10387 v11156 v10670 v11381;\
    v10293 v11135 v10502 v11360;v10392 v11163 v10677 v11388;v10326 v11142 v10551 v11367;v14666 v14\
    752 v14812 v14988;v14675 v14766 v14801 v15002;v14654 v14773 v14819 v15009;v14659 v14759 v1479\
    4 v14995;v14670 v14745 v14805 v14981"

/-- The serialization and relabeling witnesses for row 008 from column 000. -/
noncomputable def Row008From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;v03147/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    000.maskMove15 v03393/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0000.maskMove29;v03163/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove15 v03409/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove29;v06682/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove51 v06882/EN.Certificate.ReplayGluingRows.Block094.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove97 v08085/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove131 v08175/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove171;v03170/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove15 v03416/EN.Certificate\
    .ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove29;v06689/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove52 v06889/\
    EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove98 \
    v08090/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move131 v08180/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove171;v06747/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove51 v06947/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove97 v08094/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove135 v08184/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove175;v12773/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove55 v13082/EN.Certificate.ReplayGluingRows.Bl\
    ock094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove101 v12901/EN.Certificate.ReplayGluin\
    gRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove138 v13260/EN.Certificate.Rep\
    layGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove178;v12789/EN.Certifi\
    cate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove55 v13098/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove101 v1\
    2922/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve138 v13281/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove178;v12780/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove53 v13089/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove99 v12908/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove138 v13267/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove178;v12785/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove54 v13094/EN.Certificate.ReplayGluingRows.Bloc\
    k094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove100 v12915/EN.Certificate.ReplayGluingR\
    ows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove138 v13274/EN.Certificate.Repla\
    yGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove178;v12766/EN.Certifica\
    te.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove55 v13075/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove101 v128\
    94/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    138 v13253/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove178;v10319/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove67 v10586/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove108 v11102/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0001.maskMove151 v11327/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0001.maskMove187;v10359/EN.Certificate.ReplayGluingRows.Block094.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove67 v10642/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove108 v11108/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove151 v11333/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove187;v10366/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove67 v10649/EN.Cer\
    tificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove108 v1110\
    8/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove1\
    52 v11333/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove188;v10288/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove68 v10495/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove108 v11095/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove151 v11320/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove187;v10319/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove68 v10544/EN.Certificate.ReplayGluingRows.Block0\
    94.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove108 v11095/EN.Certificate.ReplayGluingRow\
    s.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove152 v11320/EN.Certificate.ReplayG\
    luingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove188;v10340/EN.Certificate\
    .ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove69 v11149/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v10593\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove15\
    3 v11374/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove189;v10387/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove70 v11156/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove109 v10670/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove153 v11381/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove189;v10293/EN.Certificate.ReplayGluingRows.Block094.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove70 v11135/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v10502/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove153 v11360/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove189;v10392/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove70 v11163/EN.Certi\
    ficate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v10677/\
    EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove15\
    3 v11388/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove189;v10326/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove70 v11142/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove109 v10551/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove153 v11367/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove189;v14666/EN.Certificate.ReplayGluingRows.Block094.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove75 v14752/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove112 v14812/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove155 v14988/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove191;v14675/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove75 v14766/EN.Certi\
    ficate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove112 v14801/\
    EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove15\
    5 v15002/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove191;v14654/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove75 v14773/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove112 v14819/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove155 v15009/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove191;v14659/EN.Certificate.ReplayGluingRows.Block094.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove75 v14759/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove112 v14794/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove155 v14995/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove191;v14670/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove75 v14745/EN.Certi\
    ficate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove112 v14805/\
    EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove15\
    5 v14981/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove191"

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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
    ";;;;;;;;;v03147 v03393;v06689 v06889 v08090 v08180;v03157 v03403;v06682 v06882 v08085 v08175;v\
    06747 v06947 v08094 v08184;v12773 v13082 v12901 v13260;v12789 v13098 v12922 v13281;v12785 v130\
    94 v12915 v13274;v12780 v13089 v12908 v13267;v12766 v13075 v12894 v13253;v10340 v10593 v11149 \
    v11374;v10387 v10670 v11156 v11381;v10392 v10677 v11163 v11388;v10293 v10502 v11135 v11360;v10\
    326 v10551 v11142 v11367;v10319 v11102 v10586 v11327;v10359 v11108 v10642 v11333;v10288 v1109\
    5 v10495 v11320;v10366 v11108 v10649 v11333;v10319 v11095 v10544 v11320;v14675 v14801 v14766 v\
    15002;v14666 v14812 v14752 v14988;v14654 v14819 v14773 v15009;v14670 v14805 v14745 v14981;v146\
    59 v14794 v14759 v14995"

/-- The serialization and relabeling witnesses for row 009 from column 000. -/
noncomputable def Row009From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;v03147/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0000.maskMove17 v03393/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c\
      1b7.MaskMoves.Part0000.maskMove31;v06689/EN.Certificate.ReplayGluingRows.Block094.Shared\
      Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove51 v06889/EN.Certificate.ReplayGluingRows.Bl\
      ock094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove97 v08090/EN.Certificate.Replay\
      GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove133 v08180/EN.Cert\
      ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove173;\
      v03157/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      0.maskMove17 v03403/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mask\
      Moves.Part0000.maskMove31;v06682/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0000.maskMove52 v06882/EN.Certificate.ReplayGluingRows.Block094.S\
      haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove98 v08085/EN.Certificate.ReplayGluingRo\
      ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove133 v08175/EN.Certificate.\
      ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove173;v06747/E\
      N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
      ve52 v06947/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Pa\
      rt0000.maskMove98 v08094/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0001.maskMove137 v08184/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0001.maskMove177;v12773/EN.Certificate.ReplayGluingRows.Blo\
      ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove56 v13082/EN.Certificate.ReplayG\
      luingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove102 v12901/EN.Certi\
      ficate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove139 v\
      13260/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001\
      .maskMove179;v12789/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mask\
      Moves.Part0000.maskMove56 v13098/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0000.maskMove102 v12922/EN.Certificate.ReplayGluingRows.Block094.\
      SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove139 v13281/EN.Certificate.ReplayGluing\
      Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove179;v12785/EN.Certificat\
      e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove53 v13094/\
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
      ove99 v12915/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
      art0001.maskMove139 v13274/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
      b7.MaskMoves.Part0001.maskMove179;v12780/EN.Certificate.ReplayGluingRows.Block094.Shared\
      Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove54 v13089/EN.Certificate.ReplayGluingRows.Bl\
      ock094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove100 v12908/EN.Certificate.Repla\
      yGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove139 v13267/EN.Cer\
      tificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove179\
      \x3bv12766/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0000.maskMove56 v13075/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.\
      MaskMoves.Part0000.maskMove102 v12894/EN.Certificate.ReplayGluingRows.Block094.SharedRow\
      sb657caa4c1b7.MaskMoves.Part0001.maskMove139 v13253/EN.Certificate.ReplayGluingRows.Bloc\
      k094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove179;v10340/EN.Certificate.ReplayG\
      luingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove67 v10593/EN.Certif\
      icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove108 v1\
      1149/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
      maskMove151 v11374/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
      oves.Part0001.maskMove187;v10387/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0000.maskMove68 v10670/EN.Certificate.ReplayGluingRows.Block094.S\
      haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove108 v11156/EN.Certificate.ReplayGluingR\
      ows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove151 v11381/EN.Certificate\
      .ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove187;v10392/\
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
      ove68 v10677/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
      art0000.maskMove108 v11163/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
      b7.MaskMoves.Part0001.maskMove151 v11388/EN.Certificate.ReplayGluingRows.Block094.Shared\
      Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove187;v10293/EN.Certificate.ReplayGluingRows.B\
      lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove68 v10502/EN.Certificate.Repla\
      yGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove108 v11135/EN.Cer\
      tificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove15\
      1 v11360/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      001.maskMove187;v10326/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
      askMoves.Part0000.maskMove68 v10551/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb\
      657caa4c1b7.MaskMoves.Part0000.maskMove108 v11142/EN.Certificate.ReplayGluingRows.Block0\
      94.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove151 v11367/EN.Certificate.ReplayGlu\
      ingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove187;v10319/EN.Certifi\
      cate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove69 v111\
      02/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
      skMove109 v10586/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
      es.Part0001.maskMove153 v11327/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0001.maskMove189;v10359/EN.Certificate.ReplayGluingRows.Block094.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove69 v11108/EN.Certificate.ReplayGluingRow\
      s.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v10642/EN.Certificate.R\
      eplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove153 v11333/EN\
      .Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMov\
      e189;v10288/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Pa\
      rt0000.maskMove70 v11095/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0000.maskMove109 v10495/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0001.maskMove153 v11320/EN.Certificate.ReplayGluingRows.Blo\
      ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove189;v10366/EN.Certificate.Replay\
      GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove69 v11108/EN.Certi\
      ficate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove110 v\
      10649/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001\
      .maskMove153 v11333/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mask\
      Moves.Part0001.maskMove190;v10319/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb65\
      7caa4c1b7.MaskMoves.Part0000.maskMove70 v11095/EN.Certificate.ReplayGluingRows.Block094.\
      SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove110 v10544/EN.Certificate.ReplayGluing\
      Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove153 v11320/EN.Certificat\
      e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove190;v14675\
      /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
      Move77 v14801/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.\
      Part0000.maskMove112 v14766/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c\
      1b7.MaskMoves.Part0001.maskMove155 v15002/EN.Certificate.ReplayGluingRows.Block094.Share\
      dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove192;v14666/EN.Certificate.ReplayGluingRows.\
      Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove76 v14812/EN.Certificate.Repl\
      ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove112 v14752/EN.Ce\
      rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove15\
      5 v14988/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      001.maskMove192;v14654/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
      askMoves.Part0000.maskMove74 v14819/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb\
      657caa4c1b7.MaskMoves.Part0000.maskMove112 v14773/EN.Certificate.ReplayGluingRows.Block0\
      94.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove155 v15009/EN.Certificate.ReplayGlu\
      ingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove192;v14670/EN.Certifi\
      cate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove79 v148\
      05/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
      skMove112 v14745/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
      es.Part0001.maskMove155 v14981/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0001.maskMove192;v14659/EN.Certificate.ReplayGluingRows.Block094.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove76 v14794/EN.Certificate.ReplayGluingRow\
      s.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove112 v14759/EN.Certificate.R\
      eplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove155 v14995/EN\
      .Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMov\
      e192"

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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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

end EN.Certificate.ReplayGluingRows.Block094.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block094.Rows008From000

open EN.Certificate.ReplayGluingRows.Block094
    EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 010 starting at column 000. -/
noncomputable def Row010From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;v17240 v17263 v17395 v17429 v17395 v17429 v17626 v17643 v25433 v25462 v25494 v25552 \
    v25494 v25552 v25590 v25609;v06694 v06894 v08093 v08183;v17241 v17264 v17396 v17430 v17396 v17\
    430 v17627 v17644 v25434 v25463 v25495 v25553 v25495 v25553 v25592 v25611;v17243 v17266 v1739\
    7 v17431 v17407 v17441 v17628 v17645 v25432 v25461 v25493 v25551 v25502 v25560 v25591 v25610;v\
    22331 v22409 v22370 v22457 v25436 v25465 v25497 v25555 v23780 v23848 v23814 v23890 v32858 v329\
    74 v32916 v33043;v22334 v22412 v22373 v22460 v25437 v25466 v25498 v25556 v23783 v23851 v23817 \
    v23893 v32862 v32978 v32920 v33047;v22332 v22410 v22371 v22458 v25433 v25462 v25494 v25552 v23\
    781 v23849 v23815 v23891 v32859 v32975 v32917 v33044;v22333 v22411 v22372 v22459 v25434 v2546\
    3 v25495 v25553 v23782 v23850 v23816 v23892 v32860 v32976 v32918 v33045;v22330 v22408 v22369 v\
    22456 v25432 v25461 v25493 v25551 v23779 v23847 v23813 v23889 v32856 v32972 v32914 v33041;v191\
    04 v19159 v19264 v19306 v20480 v20528 v20694 v20731 v27940 v27982 v27993 v28049 v29995 v30038 \
    v30086 v30177;v19105 v19160 v19265 v19307 v20489 v20537 v20695 v20732 v27943 v27985 v27994 v28\
    052 v29998 v30041 v30089 v30180;v19106 v19161 v19265 v19307 v20490 v20538 v20695 v20732 v2794\
    1 v27983 v27990 v28050 v29996 v30039 v30087 v30178;v19102 v19157 v19263 v19305 v20466 v20514 v\
    20693 v20730 v27939 v27981 v27992 v28048 v29993 v30036 v30084 v30175;v19103 v19158 v19263 v193\
    05 v20473 v20521 v20693 v20730 v27938 v27980 v27989 v28047 v29992 v30035 v30083 v30174;v19112 \
    v19272 v19167 v19314 v27942 v27984 v27991 v28051 v20481 v20701 v20529 v20738 v30004 v30096 v30\
    047 v30187;v19113 v19273 v19168 v19315 v27943 v27985 v27994 v28052 v20493 v20702 v20541 v2073\
    9 v30007 v30099 v30050 v30190;v19110 v19270 v19165 v19312 v27941 v27983 v27990 v28050 v20467 v\
    20699 v20515 v20736 v30002 v30094 v30045 v30185;v19114 v19274 v19169 v19316 v27939 v27981 v279\
    92 v28048 v20494 v20703 v20542 v20740 v30005 v30097 v30048 v30188;v19111 v19271 v19166 v19313 \
    v27938 v27980 v27989 v28047 v20474 v20700 v20522 v20737 v29994 v30093 v30037 v30184;v26288 v26\
    333 v26344 v26400 v29994 v30037 v30085 v30176 v30006 v30098 v30049 v30189 v36256 v36297 v3630\
    7 v36359;v26290 v26335 v26342 v26402 v29997 v30040 v30088 v30179 v30003 v30095 v30046 v30186 v\
    36258 v36299 v36305 v36361;v26291 v26336 v26345 v26403 v29998 v30041 v30089 v30180 v30007 v300\
    99 v30050 v30190 v36259 v36300 v36308 v36362;v26289 v26334 v26341 v26401 v29996 v30039 v30087 \
    v30178 v30002 v30094 v30045 v30185 v36257 v36298 v36304 v36360;v26287 v26332 v26343 v26399 v29\
    993 v30036 v30084 v30175 v30005 v30097 v30048 v30188 v36255 v36296 v36306 v36358"

/-- Consecutive entries of Row010From000Witnesses, part 0. -/
noncomputable def Row010From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;v17240/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Par\
    t0001.maskMove194 v17263/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove233 v17395/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove265 v17429/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove298 v17395/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove327 v17429/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove370 v17626/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove398 v17643/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove461 v25433/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove510 v25462/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove547 v254\
    94/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    580 v25552/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove606 v25494/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove634 v25552/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0005.maskMove668 v25590/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0005.maskMove690 v25609/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0005.maskMove734;v06694/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove33 v06894/EN.Certificate.ReplayGluingRows.Bloc\
    k094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove34 v08093/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove113 v08183/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove193;v17241/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove194 v17264/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove233 v173\
    96/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    265 v17430/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove298 v17396/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove328 v17430/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove371 v17627/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove398 v17644/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove461 v25434/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove510 v25463/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove547 v25495/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove580 v25553/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove606 v25495/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove635 v25553/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove669 v2\
    5592/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMo\
    ve690 v25611/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    5.maskMove734;v17243/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove194 v17266/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove233 v17397/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove267 v17431/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove300 v17407/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove327 v17441/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove370 v17628/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove400 v17645/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove463 v25432/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove510 v25461/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove547 \
    v25493/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move580 v25551/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove606 v25502/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove634 v25560/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0005.maskMove668 v25591/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0005.maskMove691 v25610/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0005.maskMove735;v22331/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove196 v22409/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v22370/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v22457/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove302 v25436/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove332 v25465\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove37\
    5 v25497/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove403 v25555/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove466 v23780/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove512 v23848/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove549 v23814/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove582 v23890/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove608 v32858/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove636 v32974/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove670 v32916/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove695 v33043/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove739;v22334/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove196 v224\
    12/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    235 v22373/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove269 v22460/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove302 v25437/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove332 v25466/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove375 v25498/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove403 v25556/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove466 v23783/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove512 v23851/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove549 v23817/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove582 v23893/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove608 v32862/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove636 v3\
    2978/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMo\
    ve670 v32920/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    5.maskMove695 v33047/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0005.maskMove739;v22332/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove196 v22410/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove235 v22371/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v22458/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove302 v25433/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove332 v25462/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove375 v25494/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove403 v25552/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove466 v23781/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove512 \
    v23849/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move549 v23815/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove582 v23891/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove608 v32859/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove636 v32975/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0005.maskMove670 v32917/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0005.maskMove695 v33044/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove739;v22333/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove196 v22411/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v22372/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v22459/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove302 v25434\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove33\
    2 v25463/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove375 v25495/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove403 v25553/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove466 v23782/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove512 v23850/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove549 v23816/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove582 v23892/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove608 v32860/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove636 v32976/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove670 v32918/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove695 v33045/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove739;v223\
    30/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    196 v22408/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove235 v22369/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove269 v22456/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove302 v25432/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove332 v25461/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove375 v25493/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove403 v25551/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove466 v23779/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove512 v23847/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove549 v23813/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove582 v23889/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove608 v3\
    2856/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve636 v32972/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    5.maskMove670 v32914/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0005.maskMove695 v33041/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0005.maskMove739;v19104/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove202 v19159/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v19264/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove273 v19306/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove306 v20480/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove336 v20528/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove379 v20694/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove412 v20731/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove475 \
    v27940/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move521 v27982/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove557 v27993/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove588 v28049/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove615 v29995/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0005.maskMove641 v30038/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0005.maskMove675 v30086/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove703 v30177/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove747;v19105/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove202 v19160/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v19265/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove273 v19307\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove30\
    6 v20489/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove336 v20537/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove379 v20695/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove412 v20732/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove475 v27943/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove521 v27985/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove557 v27994/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove588 v28052/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove615 v29998/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove641 v30041/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove675 v30089/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove703 v301\
    80/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove\
    747"

/-- Consecutive entries of Row010From000Witnesses, part 1. -/
noncomputable def Row010From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v19106/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove202 v19161/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove241 v19265/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove274 v19307/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove307 v20490/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove336 v20538/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove379 v20695/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove413 v20732/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove476 v27941/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove521 v27983/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove557 v27990/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove588 v2\
    8050/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve615 v29996/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    5.maskMove641 v30039/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0005.maskMove675 v30087/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0005.maskMove703 v30178/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0005.maskMove747;v19102/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove202 v19157/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v19263/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove273 v19305/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove306 v20466/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove336 v20514/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove379 v20693/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove412 \
    v20730/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move475 v27939/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove521 v27981/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove557 v27992/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove588 v28048/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove615 v29993/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0005.maskMove641 v30036/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove675 v30084/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove703 v30175/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove747;v19103/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove202 v19158/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v19263\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove27\
    4 v19305/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove307 v20473/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove336 v20521/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove379 v20693/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove413 v20730/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove476 v27938/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove521 v27980/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove557 v27989/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove588 v28047/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove615 v29992/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove641 v30035/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove675 v300\
    83/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove\
    703 v30174/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.\
    maskMove747;v19112/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove204 v19272/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove243 v19167/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove277 v19314/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove310 v27942/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove339 v27984/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v27991/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove418 v28051/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove481 v20481/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove524 v20701/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove559 v2\
    0529/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve590 v20738/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove617 v30004/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0005.maskMove644 v30096/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0005.maskMove677 v30047/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0005.maskMove705 v30187/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0005.maskMove749;v19113/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove204 v19273/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v19168/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove277 v19315/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove310 v27943/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove339 v27985/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 \
    v27994/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move418 v28052/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove481 v20493/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove524 v20702/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove559 v20541/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove590 v20739/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove617 v30007/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove644 v30099/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove677 v30050/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove705 v30190/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove749;v19110/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove204 v19270\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove24\
    3 v19165/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove277 v19312/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove310 v27941/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove339 v27983/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove382 v27990/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove418 v28050/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove481 v20467/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove524 v20699/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove559 v20515/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove590 v20736/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove617 v30002/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove644 v300\
    94/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove\
    677 v30045/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.\
    maskMove705 v30185/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0005.maskMove749;v19114/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove204 v19274/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove243 v19169/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove277 v19316/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove310 v27939/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove339 v27981/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v27992/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove418 v28048/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove481 v20494/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove524 v2\
    0703/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve559 v20542/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove590 v20740/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove617 v30005/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0005.maskMove644 v30097/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0005.maskMove677 v30048/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0005.maskMove705 v30188/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove749;v19111/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove204 v19271/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v19166/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove277 v19313/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove310 v27938/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove339 \
    v27980/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move382 v27989/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove418 v28047/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove481 v20474/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove524 v20700/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove559 v20522/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove590 v20737/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove617 v29994/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove645 v30093/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove677 v30037/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove706 v30184/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove749;v26288\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove20\
    6 v26333/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove247 v26344/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove279 v26400/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove314 v29994/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove344 v30037/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove385 v30085/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove420 v30176/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove484 v30006/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove528 v30098/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove565 v30049/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove594 v30189/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove623 v362\
    56/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove\
    648 v36297/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.\
    maskMove679 v36307/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0005.maskMove708 v36359/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0005.maskMove751;v26290/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove206 v26335/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove247 v26342/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove279 v26402/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v29997/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove344 v30040/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove385 v30088/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove420 v30179/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove484 v3\
    0003/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve528 v30095/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove565 v30046/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove594 v30186/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove623 v36258/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0005.maskMove648 v36299/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0005.maskMove679 v36305/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove708 v36361/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove751"

/-- Consecutive entries of Row010From000Witnesses, part 2. -/
noncomputable def Row010From000WitnessesChunk2 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v26291/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove206 v26336/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove247 v26345/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove279 v26403/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 \
    v29998/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move344 v30041/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove385 v30089/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove420 v30180/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove484 v30007/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove528 v30099/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove565 v30050/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove594 v30190/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove623 v36259/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove648 v36300/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove679 v36308/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove708 v36362\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove75\
    1;v26289/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove206 v26334/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove247 v26341/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove279 v26401/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove314 v29996/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove344 v30039/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove385 v30087/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove420 v30178/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove484 v30002/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove528 v30094/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove565 v30045/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove594 v301\
    85/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    623 v36257/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.\
    maskMove648 v36298/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0005.maskMove679 v36304/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0005.maskMove708 v36360/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0005.maskMove751;v26287/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove206 v26332/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove247 v26343/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove279 v26399/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v29993/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove344 v30036/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove385 v30084/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove420 v3\
    0175/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve484 v30005/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove528 v30097/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove565 v30048/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove594 v30188/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove623 v36255/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0005.maskMove648 v36296/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove679 v36306/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove708 v36358/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove751"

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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template24
      (Row010From000Witnesses[(indexAfter (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row010From000[(indexAfter (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row010From000Slice0Cell1 : Row010From000Claim (indexAfter (n := 34) 10 (indexFromSlice
    (0 : Fin ((24 + 15) / 16)) ⟨1, by decide⟩)) := by
  decide +kernel

theorem Row010From000Slice0Cell2 : Row010From000Claim (indexAfter (n := 34) 10 (indexFromSlice
    (0 : Fin ((24 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 10) (Row010From000Column (indexAfter
    (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
    ";;;;;;;;;;;v03162 v03408;v06687 v06887 v08089 v08179;v06752 v06952 v08100 v08190;v12779 v1308\
    8 v12907 v13266;v12795 v13104 v12928 v13287;v12788 v13097 v12921 v13280;v12784 v13093 v12914 v\
    13273;v12772 v13081 v12900 v13259;v10344 v10598 v11155 v11380;v10390 v10675 v11162 v11387;v103\
    97 v10682 v11169 v11394;v10298 v10507 v11141 v11366;v10331 v10556 v11148 v11373;v10323 v11107 \
    v10591 v11332;v10363 v11114 v10647 v11339;v10291 v11101 v10500 v11326;v10370 v11114 v10654 v11\
    339;v10324 v11101 v10549 v11326;v14676 v14804 v14772 v15008;v14668 v14818 v14758 v14994;v1465\
    6 v14825 v14779 v15015;v14673 v14811 v14751 v14987;v14662 v14800 v14765 v15001"

/-- The serialization and relabeling witnesses for row 011 from column 000. -/
noncomputable def Row011From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;v03162/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove17 v03408/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove31;v06687/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove52 v06887/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove98 v08089/EN.Certificate.ReplayGluingRows.Block094.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove134 v08179/EN.Certificate.ReplayGluingRows.Block094\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove174;v06752/EN.Certificate.ReplayGluingRows.\
    Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove52 v06952/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove98 v08100/EN.Certificate.Rep\
    layGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove137 v08190/EN.Certifi\
    cate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove177;v12779/EN\
    .Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove56 v1\
    3088/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve102 v12907/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove139 v13266/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove179;v12795/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove56 v13104/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove102 v12928/EN.Certificate.ReplayGluingRows.Block094.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0001.maskMove139 v13287/EN.Certificate.ReplayGluingRows.Block094.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove179;v12788/EN.Certificate.ReplayGluingRows.Bl\
    ock094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove53 v13097/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove99 v12921/EN.Certificate.Repla\
    yGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove139 v13280/EN.Certifica\
    te.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove179;v12784/EN.C\
    ertificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove54 v130\
    93/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    100 v12914/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove139 v13273/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove179;v12772/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove56 v13081/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove102 v12900/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0001.maskMove139 v13259/EN.Certificate.ReplayGluingRows.Block094.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove179;v10344/EN.Certificate.ReplayGluingRows.Bloc\
    k094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove67 v10598/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove108 v11155/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove151 v11380/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove187;v10390/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove67 v1067\
    5/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove1\
    08 v11162/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove151 v11387/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0001.maskMove187;v10397/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove68 v10682/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove108 v11169/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove151 v11394/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove187;v10298/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove68 v10507/EN.Certificate.ReplayGluingRow\
    s.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove108 v11141/EN.Certificate.ReplayG\
    luingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove151 v11366/EN.Certificate\
    .ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove187;v10331/EN.Cer\
    tificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove68 v10556\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove10\
    8 v11148/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove151 v11373/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove187;v10323/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove69 v11107/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove109 v10591/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove153 v11332/EN.Certificate.ReplayGluingRows.Block094.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove189;v10363/EN.Certificate.ReplayGluingRows.Block0\
    94.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove69 v11114/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v10647/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove153 v11339/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove189;v10291/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove69 v11101/\
    EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove10\
    9 v10500/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove153 v11326/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove189;v10370/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove69 v11114/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove110 v10654/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove153 v11339/EN.Certificate.ReplayGluingRows.Block094.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove190;v10324/EN.Certificate.ReplayGluingRows.Block0\
    94.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove70 v11101/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove110 v10549/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove153 v11326/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove190;v14676/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove71 v14804/\
    EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove11\
    1 v14772/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove155 v15008/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove192;v14668/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove76 v14818/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove112 v14758/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove155 v14994/EN.Certificate.ReplayGluingRows.Block094.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove192;v14656/EN.Certificate.ReplayGluingRows.Block0\
    94.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove74 v14825/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove112 v14779/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove155 v15015/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove192;v14673/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove76 v14811/\
    EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove11\
    2 v14751/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove155 v14987/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove192;v14662/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove76 v14800/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove112 v14765/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove155 v15001/EN.Certificate.ReplayGluingRows.Block094.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove192"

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
  decide +kernel

theorem Row011From000Slice0Cell1 : Row011From000Claim (indexAfter (n := 34) 11 (indexFromSlice
    (0 : Fin ((23 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 11) (Row011From000Column (indexAfter
    (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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

end EN.Certificate.ReplayGluingRows.Block094.Rows008From000
end
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block094 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block094



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block094.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block094.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The serialized patterns and relabeling witnesses for the flag-pair cells. -/
def gluingRows : Array (Array (List PatternKey × List (ℕ × ReplayPermutation))) := #[
  EN.Certificate.ReplayGluingRows.Block094.Rows000From000.Row000From000,
  EN.Certificate.ReplayGluingRows.Block094.Rows000From000.Row001From000,
  EN.Certificate.ReplayGluingRows.Block094.Rows000From000.Row002From000,
  EN.Certificate.ReplayGluingRows.Block094.Rows000From000.Row003From000,
  EN.Certificate.ReplayGluingRows.Block094.Rows000From000.Row004From000,
  EN.Certificate.ReplayGluingRows.Block094.Rows000From000.Row005From000,
  EN.Certificate.ReplayGluingRows.Block094.Rows000From000.Row006From000,
  EN.Certificate.ReplayGluingRows.Block094.Rows000From000.Row007From000,
  EN.Certificate.ReplayGluingRows.Block094.Rows008From000.Row008From000,
  EN.Certificate.ReplayGluingRows.Block094.Rows008From000.Row009From000,
  EN.Certificate.ReplayGluingRows.Block094.Rows008From000.Row010From000,
  EN.Certificate.ReplayGluingRows.Block094.Rows008From000.Row011From000,
  EN.Certificate.ReplayGluingRows.Block094.Rows008From000.Row012From000,
  EN.Certificate.ReplayGluingRows.Block094.Rows008From000.Row013From000,
  EN.Certificate.ReplayGluingRows.Block094.Rows008From000.Row014From000,
  EN.Certificate.ReplayGluingRows.Block094.Rows008From000.Row015From000,
  EN.Certificate.ReplayGluingRows.Block094.Rows016From000.Row016From000,
  EN.Certificate.ReplayGluingRows.Block094.Rows016From000.Row017From000,
  EN.Certificate.ReplayGluingRows.Block094.Rows016From000.Row018From000,
  EN.Certificate.ReplayGluingRows.Block094.Rows016From000.Row019From000,
  EN.Certificate.ReplayGluingRows.Block094.Rows016From000.Row020From000,
  EN.Certificate.ReplayGluingRows.Block094.Rows016From000.Row021From000,
  EN.Certificate.ReplayGluingRows.Block094.Rows016From000.Row022From000,
  EN.Certificate.ReplayGluingRows.Block094.Rows016From000.Row023From000,
  EN.Certificate.ReplayGluingRows.Block094.Rows024From000.Row024From000,
  EN.Certificate.ReplayGluingRows.Block094.Rows024From000.Row025From000,
  EN.Certificate.ReplayGluingRows.Block094.Rows024From000.Row026From000,
  EN.Certificate.ReplayGluingRows.Block094.Rows024From000.Row027From000,
  EN.Certificate.ReplayGluingRows.Block094.Rows024From000.Row028From000,
  EN.Certificate.ReplayGluingRows.Block094.Rows024From000.Row029From000,
  EN.Certificate.ReplayGluingRows.Block094.Rows024From000.Row030From000,
  EN.Certificate.ReplayGluingRows.Block094.Rows024From000.Row031From000,
  EN.Certificate.ReplayGluingRows.Block094.Rows032From000.Row032From000,
  EN.Certificate.ReplayGluingRows.Block094.Rows032From000.Row033From000
]

/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
  (((gluingRows[i.val]?.getD #[])[j.val]?.getD ([], [])).1)

theorem cellsOK (i j : Fin block.flags.size) (hupper : i ≤ j) :
    ∃ F G, decodeFlag root block.flags[i.val] = some F ∧
      decodeFlag root block.flags[j.val] = some G ∧
      RootedFlag.replayGluing F G = some (keys i j) := by
  fin_cases i
  · exact EN.Certificate.ReplayGluingRows.Block094.Rows000From000.Row000From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block094.Rows000From000.Row001From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block094.Rows000From000.Row002From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block094.Rows000From000.Row003From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block094.Rows000From000.Row004From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block094.Rows000From000.Row005From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block094.Rows000From000.Row006From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block094.Rows000From000.Row007From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block094.Rows008From000.Row008From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block094.Rows008From000.Row009From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block094.Rows008From000.Row010From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block094.Rows008From000.Row011From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block094.Rows008From000.Row012From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block094.Rows008From000.Row013From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block094.Rows008From000.Row014From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block094.Rows008From000.Row015From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block094.Rows016From000.Row016From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block094.Rows016From000.Row017From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block094.Rows016From000.Row018From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block094.Rows016From000.Row019From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block094.Rows016From000.Row020From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block094.Rows016From000.Row021From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block094.Rows016From000.Row022From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block094.Rows016From000.Row023From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block094.Rows024From000.Row024From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block094.Rows024From000.Row025From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block094.Rows024From000.Row026From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block094.Rows024From000.Row027From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block094.Rows024From000.Row028From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block094.Rows024From000.Row029From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block094.Rows024From000.Row030From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block094.Rows024From000.Row031From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block094.Rows032From000.Row032From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block094.Rows032From000.Row033From000OK j hupper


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
    EN.Certificate.ReplaySquareRows.Block094.matrixQ (reflectUpperKeys keys)

theorem table_nonneg {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate table (fun K => tK K H w D) :=
  replayBlock_nonneg_upper H w D block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block094.matrixQ_eq
    (fun i j hij _ => keys_eq i j hij) weightsOK hD hmax hw

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := replayBlockTerms EN.Certificate.ReplaySquareRows.Block094.matrixQ
    (reflectUpperKeys keys)

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ block.flags.size) : ReplayTerms :=
  replayBlockTermsSlice EN.Certificate.ReplaySquareRows.Block094.matrixQ (reflectUpperKeys keys)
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


end EN.Certificate.ReplayVerifiedBlock.Block094
end
end
