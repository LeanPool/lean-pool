/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.RowLiteral
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block038.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Targets
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingTemplateBridge
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Replay.Keys.P066
public import LeanPool.ErdosNesetril.Replay.Keys.P067
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block055Matrix
public import LeanPool.ErdosNesetril.Replay.Batches.GluingBlock058.B0001
public import LeanPool.ErdosNesetril.Replay.Batches.GluingBlock058.B0002

/-! Check gluing witnesses and assemble the verified table for block 058. -/

@[expose] public section

/- ENReplay.Batches.GluingBlock058.B0000 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block058.Rows000From000

open EN.Certificate.ReplayGluingRows.Block058
    EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 000 starting at column 000. -/
noncomputable def Row000From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    "v01372 v02149;v01309 v02065;v01388 v02181;v02513 v02772;v02526 v02696;v02539 v02751;v02717 v03\
    055;v02586 v02882;v02738 v03000;v02675 v02979;v09747 v09890 v10939 v11033;v09785 v10037 v1096\
    2 v11071;v09770 v09967 v10967 v11058;v09781 v09932 v10949 v11040;v09574 v12566 v10009 v12735;v\
    09520 v12528 v09834 v12621;v09581 v12573 v09960 v12717;v09586 v12578 v10023 v12742;v09553 v125\
    59 v09925 v12689;v09534 v09706 v10399 v10719;v09513 v09638 v10366 v10649;v09541 v09713 v10380 \
    v10712;v09548 v09678 v10406 v10698;v09553 v09692 v10392 v10677;v06298 v08761 v09125 v12062;v06\
    221 v08670 v09099 v12030;v06305 v08768 v09135 v12072;v06312 v08796 v09130 v12079;v06326 v0878\
    2 v09135 v12072;v09600 v10044 v12818 v13127;v09567 v09939 v12806 v13115;v09527 v09848 v12773 v\
    13082;v09586 v10023 v12822 v13131;v09593 v09974 v12773 v13082"

/-- The serialization and relabeling witnesses for row 000 from column 000. -/
noncomputable def Row000From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    "v01372/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move0 v02149/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove19;v01309/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove1 v02065/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove20;v01388/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove1 v02181/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove20;v02513/EN.Certificate.ReplayGluingRows.Block058.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove6 v02772/EN.Certificate.ReplayGluingRows.Block058.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove22;v02526/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove6 v02696/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove21;v02539/EN.Certificate.ReplayG\
    luingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove4 v02751/EN.Certificate.R\
    eplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove21;v02717/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove9 v03055/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove23;v02\
    586/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
    e9 v02882/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove23;v02738/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove9 v03000/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove24;v02675/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove10 v02979/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove23;v09747/EN.Certificate.ReplayGluingRows.Block058.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove33 v09890/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove70 v10939/EN.Certificate.ReplayGluingRows.Bloc\
    k058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove102 v11033/EN.Certificate.ReplayGluingR\
    ows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove142;v09785/EN.Certificate.Repla\
    yGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove33 v10037/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove70 v10962/EN.Cer\
    tificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove101 v1107\
    1/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove1\
    41;v09770/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove35 v09967/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove70 v10967/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove105 v11058/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove142;v09781/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove36 v09932/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove70 v10949/EN.Certificate.ReplayGluingRows.Block058\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove103 v11040/EN.Certificate.ReplayGluingRows.\
    Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove144;v09574/EN.Certificate.ReplayGlu\
    ingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove37 v12566/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove71 v10009/EN.Certifi\
    cate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove108 v12735/EN\
    .Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove145;v\
    09520/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove37 v12528/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove71 v09834/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove108 v12621/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove145;v09581/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove37 v12573/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove71 v09960/EN.Certificate.ReplayGluingRows.Block058.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove108 v12717/EN.Certificate.ReplayGluingRows.Bloc\
    k058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove145;v09586/EN.Certificate.ReplayGluingR\
    ows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove37 v12578/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove73 v10023/EN.Certificate\
    .ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove108 v12742/EN.Cer\
    tificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove145;v0955\
    3/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove3\
    8 v12559/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove72 v09925/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove108 v12689/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0001.maskMove145;v09534/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove52 v09706/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove84 v10399/EN.Certificate.ReplayGluingRows.Block058.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove119 v10719/EN.Certificate.ReplayGluingRows.Block058\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove154;v09513/EN.Certificate.ReplayGluingRows.\
    Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove52 v09638/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v10366/EN.Certificate.Rep\
    layGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove119 v10649/EN.Certifi\
    cate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove154;v09541/EN\
    .Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove52 v0\
    9713/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve84 v10380/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove119 v10712/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove154;v09548/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove52 v09678/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove84 v10406/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove119 v10698/EN.Certificate.ReplayGluingRows.Block058.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove154;v09553/EN.Certificate.ReplayGluingRows.Bloc\
    k058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove52 v09692/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove85 v10392/EN.Certificate.ReplayG\
    luingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove118 v10677/EN.Certificate\
    .ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove154;v06298/EN.Cer\
    tificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove56 v08761\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove9\
    3 v09125/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove123 v12062/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove159;v06221/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove56 v08670/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove93 v09099/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove124 v12030/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove160;v06305/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove56 v08768/EN.Certificate.ReplayGluingRows.\
    Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove93 v09135/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove124 v12072/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove160;v06312/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove56 v08796/EN\
    .Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove93 v0\
    9130/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve123 v12079/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove159;v06326/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove56 v08782/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove93 v09135/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove126 v12072/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove162;v09600/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove63 v10044/EN.Certificate.ReplayGluingRows.Bloc\
    k058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove97 v12818/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove134 v13127/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove170;v09567/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove64 v09939/EN.Cer\
    tificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove97 v12806\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove13\
    2 v13115/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove168;v09527/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove63 v09848/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove97 v12773/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove132 v13082/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove168;v09586/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove63 v10023/EN.Certificate.ReplayGluingRows.Block058\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove97 v12822/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove134 v13131/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove170;v09593/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove64 v09974/EN.Certifi\
    cate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove97 v12773/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove133 v1\
    3082/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve169"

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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template0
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template0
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template0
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
    ";v01293 v02049;v01351 v02128;v02526 v02696;v02539 v02662;v02539 v02675;v02641 v03034;v025\
      65 v02861;v02675 v02958;v02662 v02958;v09747 v09876 v10933 v11015;v09774 v10002 v10949 v\
      11040;v09781 v09953 v10949 v11026;v09770 v09918 v10946 v11021;v09541 v12549 v09988 v1270\
      3;v09513 v12521 v09827 v12614;v09553 v12559 v09953 v12696;v09560 v12559 v10002 v12689;v0\
      9548 v12556 v09918 v12685;v09567 v09720 v10347 v10572;v09527 v09652 v10319 v10544;v0959\
      3 v09725 v10340 v10565;v09560 v09692 v10333 v10558;v09586 v09678 v10326 v10551;v06263 v0\
      8719 v09099 v12030;v06214 v08663 v09094 v12025;v06270 v08726 v09118 v12049;v06277 v0875\
      4 v09105 v12056;v06291 v08740 v09118 v12049;v09607 v10037 v12806 v13115;v09560 v09932 v1\
      2802 v13111;v09527 v09841 v12766 v13075;v09593 v10016 v12812 v13121;v09586 v09967 v1276\
      6 v13075"

/-- The serialization and relabeling witnesses for row 001 from column 000. -/
noncomputable def Row001From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";v01293/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mas\
    kMove0 v02049/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove19;v01351/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove0 v02128/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove19;v02526/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove2 v02696/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove22;v02539/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove7 v02662/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove22;v02539/EN.Certificate.ReplayGluingRows.Bl\
    ock058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove3 v02675/EN.Certificate.ReplayGluingR\
    ows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove22;v02641/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove9 v03034/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove23;v02565/EN.Certi\
    ficate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove9 v02861/EN\
    .Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove23;v0\
    2675/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve9 v02958/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove24;v02662/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove9 v02958/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove23;v09747/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove34 v09876/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0000.maskMove70 v10933/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0000.maskMove101 v11015/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove141;v09774/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove34 v10002/EN.Certificate.ReplayGluin\
    gRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove70 v10949/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove101 v11040/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove141;v09781/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove35 v09\
    953/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
    e70 v10949/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove104 v11026/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove141;v09770/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove36 v09918/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove70 v10946/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove104 v11021/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove141;v09541/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove37 v12549/EN.Certificate.ReplayGluingRow\
    s.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove71 v09988/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove108 v12703/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove146;v09513/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove37 v12521/\
    EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove71 \
    v09827/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move108 v12614/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove145;v09553/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove37 v12559/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove71 v09953/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove108 v12696/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove146;v09560/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove37 v12559/EN.Certificate.ReplayGluingRows.Bl\
    ock058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove74 v10002/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove108 v12689/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove146;v09548/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove37 v12556/EN.C\
    ertificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove73 v099\
    18/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    108 v12685/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove145;v09567/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove52 v09720/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove85 v10347/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove118 v10572/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove154;v09527/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove51 v09652/EN.Certificate.ReplayGluingRows.Block0\
    58.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v10319/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove118 v10544/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove154;v09593/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove52 v09725/EN.Certi\
    ficate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove85 v10340/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove118 \
    v10565/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move154;v09560/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    000.maskMove51 v09692/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0000.maskMove84 v10333/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove118 v10558/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove154;v09586/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0000.maskMove51 v09678/EN.Certificate.ReplayGluingRows.Block058.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove85 v10326/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove118 v10551/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove154;v06263/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove56 v08719/EN.Certifica\
    te.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove93 v09099/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove123 v120\
    30/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    159;v06214/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove56 v08663/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove93 v09094/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove123 v12025/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove159;v06270/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove56 v08726/EN.Certificate.ReplayGluingRows.Block058.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove93 v09118/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove123 v12049/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove159;v06277/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove56 v08754/EN.Certificate.R\
    eplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove93 v09105/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove123 v12056/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove159;\
    v06291/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move56 v08740/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove93 v09118/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove125 v12049/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove161;v09607/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove63 v10037/EN.Certificate.ReplayGluingRows.Block058.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove97 v12806/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove134 v13115/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove170;v09560/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove64 v09932/EN.Certificate.Repla\
    yGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove97 v12802/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove134 v13111/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove170;v095\
    27/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    64 v09841/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove97 v12766/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove132 v13075/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove168;v09593/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove63 v10016/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove97 v12812/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove134 v13121/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove170;v09586/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove64 v09967/EN.Certificate.ReplayGlu\
    ingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove97 v12766/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove133 v13075/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove169"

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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template0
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template0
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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

end EN.Certificate.ReplayGluingRows.Block058.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block058.Rows000From000

open EN.Certificate.ReplayGluingRows.Block058
    EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 002 starting at column 000. -/
noncomputable def Row002From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;v01430 v02260;v02539 v02751;v02539 v02675;v02526 v02738;v02751 v03076;v02607 v02903;v02751 v\
    02979;v02696 v03000;v09754 v09883 v10949 v11026;v09796 v10023 v10967 v11058;v09785 v09960 v109\
    62 v11053;v09774 v09925 v10949 v11026;v09593 v12582 v10016 v12728;v09527 v12538 v09841 v12632;\
    v09586 v12578 v09967 v12724;v09607 v12573 v10037 v12717;v09560 v12559 v09932 v12696;v09560 v09\
    725 v10333 v10614;v09527 v09659 v10319 v10586;v09586 v09739 v10326 v10607;v09567 v09699 v1034\
    7 v10600;v09593 v09685 v10340 v10593;v06319 v08789 v09135 v12072;v06242 v08698 v09118 v12049;v\
    06347 v08824 v09161 v12114;v06368 v08894 v09147 v12125;v06389 v08873 v09173 v12120;v09560 v100\
    02 v12773 v13082;v09548 v09918 v12766 v13075;v09513 v09827 v12780 v13089;v09541 v09988 v12789 \
    v13098;v09553 v09953 v12785 v13094"

/-- The serialization and relabeling witnesses for row 002 from column 000. -/
noncomputable def Row002From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;v01430/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove0 v02260/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    000.maskMove19;v02539/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0000.maskMove5 v02751/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove22;v02539/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove8 v02675/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove21;v02526/EN.Certificate.ReplayGluingRows.Block058.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove5 v02738/EN.Certificate.ReplayGluingRows.Block058\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove22;v02751/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove9 v03076/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove23;v02607/EN.Certificate.Repla\
    yGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove9 v02903/EN.Certificate\
    .ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove23;v02751/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove10 v02979/\
    EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove24;\
    v02696/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move10 v03000/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove23;v09754/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove36 v09883/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove70 v10949/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove105 v11026/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove142;v09796/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove35 v10023/EN.Certificate.ReplayGluingRows.Bloc\
    k058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove70 v10967/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove106 v11058/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove143;v09785/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove35 v09960/EN.Cer\
    tificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove70 v10962\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove10\
    4 v11053/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove141;v09774/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove36 v09925/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove70 v10949/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove107 v11026/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove144;v09593/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove37 v12582/EN.Certificate.ReplayGluingRows.Block058\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove74 v10016/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove108 v12728/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove146;v09527/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove38 v12538/EN.Certifi\
    cate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove72 v09841/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove108 v1\
    2632/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve145;v09586/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove38 v12578/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove74 v09967/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove108 v12724/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove145;v09607/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove37 v12573/EN.Certificate.ReplayGluingRows.Block058.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove73 v10037/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove108 v12717/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove146;v09560/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove38 v12559/EN.Certificate\
    .ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove73 v09932/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove108 v12696\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove14\
    5;v09560/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove52 v09725/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove84 v10333/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove119 v10614/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove154;v09527/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove52 v09659/EN.Certificate.ReplayGluingRows.Block058.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v10319/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove119 v10586/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove154;v09586/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove52 v09739/EN.Certificate.Rep\
    layGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove85 v10326/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove119 v10607/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove154;v0\
    9567/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve51 v09699/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove84 v10347/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove119 v10600/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove154;v09593/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove51 v09685/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove85 v10340/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove119 v10593/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove154;v06319/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove56 v08789/EN.Certificate.ReplayG\
    luingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove93 v09135/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove123 v12072/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove159;v06242\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove5\
    6 v08698/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove93 v09118/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove124 v12049/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0001.maskMove160;v06347/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove56 v08824/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove93 v09161/EN.Certificate.ReplayGluingRows.Block058.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove123 v12114/EN.Certificate.ReplayGluingRows.Block058\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove159;v06368/EN.Certificate.ReplayGluingRows.\
    Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove56 v08894/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove93 v09147/EN.Certificate.Rep\
    layGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove123 v12125/EN.Certifi\
    cate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove159;v06389/EN\
    .Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove56 v0\
    8873/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve93 v09173/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove123 v12120/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove159;v09560/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove63 v10002/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove97 v12773/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0001.maskMove134 v13082/EN.Certificate.ReplayGluingRows.Block058.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove170;v09548/EN.Certificate.ReplayGluingRows.Bloc\
    k058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove63 v09918/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove97 v12766/EN.Certificate.ReplayG\
    luingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove134 v13075/EN.Certificate\
    .ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove170;v09513/EN.Cer\
    tificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove63 v09827\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove9\
    7 v12780/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove134 v13089/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove170;v09541/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove63 v09988/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove97 v12789/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove134 v13098/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove170;v09553/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove63 v09953/EN.Certificate.ReplayGluingRows.\
    Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove97 v12785/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove134 v13094/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove170"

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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template0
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
    ";;;v01372 v02149;v01309 v02065;v01388 v02181;v02717 v03055;v02738 v03000;v02586 v02882;v02675 \
    v02979;v07607 v07801 v10347 v10572;v07601 v07848 v10380 v10712;v07581 v07768 v10333 v10614;v07\
    612 v07808 v10300 v10523;v09574 v12566 v10009 v12735;v09581 v12573 v09960 v12717;v09520 v1252\
    8 v09834 v12621;v09586 v12578 v10023 v12742;v09553 v12559 v09925 v12689;v05616 v06550 v08418 v\
    09002;v05511 v06424 v08357 v08928;v05588 v06515 v08398 v08976;v05623 v06564 v08431 v09021;v056\
    30 v06571 v08424 v09014;v09600 v10044 v12818 v13127;v09567 v09939 v12806 v13115;v09527 v09848 \
    v12773 v13082;v09586 v10023 v12822 v13131;v09593 v09974 v12773 v13082;v06298 v08761 v09125 v12\
    062;v06221 v08670 v09099 v12030;v06305 v08768 v09135 v12072;v06312 v08796 v09130 v12079;v0632\
    6 v08782 v09135 v12072"

/-- The serialization and relabeling witnesses for row 003 from column 000. -/
noncomputable def Row003From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;v01372/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove11 v02149/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove25;v01309/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove12 v02065/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove26;v01388/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0000.maskMove12 v02181/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0000.maskMove26;v02717/EN.Certificate.ReplayGluingRows.Block058.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove13 v03055/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove28;v02738/EN.Certificate.ReplayGluingR\
    ows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove13 v03000/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove27;v02586/EN.Certificate\
    .ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove13 v02882/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove28;v02675/\
    EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove14 \
    v02979/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move28;v07607/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove39 v07801/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove75 v10347/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove109 v10572/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove147;v07601/EN.Certificate.ReplayGluingRows.Block058.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove39 v07848/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove75 v10380/EN.Certificate.ReplayGluingRows.Bloc\
    k058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove110 v10712/EN.Certificate.ReplayGluingR\
    ows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove147;v07581/EN.Certificate.Repla\
    yGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove40 v07768/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove75 v10333/EN.Cer\
    tificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove110 v1061\
    4/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove1\
    47;v07612/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove39 v07808/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove76 v10300/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove110 v10523/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove147;v09574/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove45 v12566/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove80 v10009/EN.Certificate.ReplayGluingRows.Block058\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove113 v12735/EN.Certificate.ReplayGluingRows.\
    Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove151;v09581/EN.Certificate.ReplayGlu\
    ingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove45 v12573/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove80 v09960/EN.Certifi\
    cate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove113 v12717/EN\
    .Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove151;v\
    09520/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove45 v12528/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove80 v09834/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove113 v12621/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove151;v09586/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove45 v12578/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove78 v10023/EN.Certificate.ReplayGluingRows.Block058.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove113 v12742/EN.Certificate.ReplayGluingRows.Bloc\
    k058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove151;v09553/EN.Certificate.ReplayGluingR\
    ows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove46 v12559/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove81 v09925/EN.Certificate\
    .ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove113 v12689/EN.Cer\
    tificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove151;v0561\
    6/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove5\
    3 v06550/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove86 v08418/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove120 v09002/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0001.maskMove155;v05511/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove53 v06424/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove86 v08357/EN.Certificate.ReplayGluingRows.Block058.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove121 v08928/EN.Certificate.ReplayGluingRows.Block058\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove156;v05588/EN.Certificate.ReplayGluingRows.\
    Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove53 v06515/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove86 v08398/EN.Certificate.Rep\
    layGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove120 v08976/EN.Certifi\
    cate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove155;v05623/EN\
    .Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove53 v0\
    6564/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve86 v08431/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove121 v09021/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove156;v05630/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove53 v06571/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove86 v08424/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove121 v09014/EN.Certificate.ReplayGluingRows.Block058.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove156;v09600/EN.Certificate.ReplayGluingRows.Bloc\
    k058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v10044/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove94 v12818/EN.Certificate.ReplayG\
    luingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove127 v13127/EN.Certificate\
    .ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove163;v09567/EN.Cer\
    tificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove58 v09939\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove9\
    4 v12806/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove128 v13115/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove164;v09527/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove57 v09848/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove94 v12773/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove128 v13082/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove164;v09586/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v10023/EN.Certificate.ReplayGluingRows.\
    Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove94 v12822/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove127 v13131/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove163;v09593/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove58 v09974/EN\
    .Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove94 v1\
    2773/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve129 v13082/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove165;v06298/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove65 v08761/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove98 v09125/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove135 v12062/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove171;v06221/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove65 v08670/EN.Certificate.ReplayGluingRows.Bloc\
    k058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove98 v09099/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove136 v12030/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove172;v06305/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove65 v08768/EN.Cer\
    tificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove98 v09135\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove13\
    6 v12072/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove172;v06312/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove65 v08796/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove98 v09130/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove135 v12079/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove171;v06326/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove65 v08782/EN.Certificate.ReplayGluingRows.Block058\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove98 v09135/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove138 v12072/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove174"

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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template9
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template9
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template9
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template9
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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

end EN.Certificate.ReplayGluingRows.Block058.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block058.Rows000From000

open EN.Certificate.ReplayGluingRows.Block058
    EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 004 starting at column 000. -/
noncomputable def Row004From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;v01293 v02049;v01351 v02128;v02641 v03034;v02675 v02958;v02565 v02861;v02662 v02958;v\
      07581 v07794 v10319 v10544;v07570 v07828 v10359 v10642;v07577 v07762 v10319 v10586;v0758\
      1 v07794 v10288 v10495;v09541 v12549 v09988 v12703;v09553 v12559 v09953 v12696;v09513 v1\
      2521 v09827 v12614;v09560 v12559 v10002 v12689;v09548 v12556 v09918 v12685;v05553 v0647\
      3 v08357 v08928;v05497 v06410 v08344 v08915;v05546 v06466 v08350 v08921;v05560 v06487 v0\
      8385 v08963;v05567 v06494 v08378 v08956;v09607 v10037 v12806 v13115;v09560 v09932 v1280\
      2 v13111;v09527 v09841 v12766 v13075;v09593 v10016 v12812 v13121;v09586 v09967 v12766 v1\
      3075;v06263 v08719 v09099 v12030;v06214 v08663 v09094 v12025;v06270 v08726 v09118 v12049\
      \x3bv06277 v08754 v09105 v12056;v06291 v08740 v09118 v12049"

/-- The serialization and relabeling witnesses for row 004 from column 000. -/
noncomputable def Row004From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;v01293/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove11 v02049/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove25;v01351/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove11 v02128/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove25;v02641/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove13 v03034/EN.Certificate.ReplayGluingRows.Block058.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove28;v02675/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove13 v02958/EN.Certificate.ReplayGluingRows.Bl\
    ock058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove27;v02565/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove13 v02861/EN.Certificate.Repla\
    yGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove28;v02662/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove13 v02958/EN.Cer\
    tificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove28;v07581\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove3\
    9 v07794/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove75 v10319/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove109 v10544/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0001.maskMove147;v07570/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove41 v07828/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove76 v10359/EN.Certificate.ReplayGluingRows.Block058.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove110 v10642/EN.Certificate.ReplayGluingRows.Block058\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove147;v07577/EN.Certificate.ReplayGluingRows.\
    Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove39 v07762/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove75 v10319/EN.Certificate.Rep\
    layGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove110 v10586/EN.Certifi\
    cate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove147;v07581/EN\
    .Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove41 v0\
    7794/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve76 v10288/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove110 v10495/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove147;v09541/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove45 v12549/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove80 v09988/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove113 v12703/EN.Certificate.ReplayGluingRows.Block058.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove150;v09553/EN.Certificate.ReplayGluingRows.Bloc\
    k058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove45 v12559/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove80 v09953/EN.Certificate.ReplayG\
    luingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove113 v12696/EN.Certificate\
    .ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove150;v09513/EN.Cer\
    tificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove45 v12521\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove8\
    0 v09827/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove113 v12614/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove151;v09560/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove45 v12559/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove79 v10002/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove113 v12689/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove150;v09548/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove45 v12556/EN.Certificate.ReplayGluingRows.\
    Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove78 v09918/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove113 v12685/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove151;v05553/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove53 v06473/EN\
    .Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove86 v0\
    8357/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve120 v08928/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove155;v05497/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove53 v06410/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove86 v08344/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove120 v08915/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove155;v05546/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove53 v06466/EN.Certificate.ReplayGluingRows.Bloc\
    k058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove86 v08350/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove120 v08921/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove155;v05560/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove53 v06487/EN.Cer\
    tificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove86 v08385\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove12\
    0 v08963/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove155;v05567/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove53 v06494/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove86 v08378/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove120 v08956/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove155;v09607/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v10037/EN.Certificate.ReplayGluingRows.Block058\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove94 v12806/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove127 v13115/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove163;v09560/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove58 v09932/EN.Certifi\
    cate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove94 v12802/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove127 v1\
    3111/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve163;v09527/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove58 v09841/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove94 v12766/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove128 v13075/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove164;v09593/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove57 v10016/EN.Certificate.ReplayGluingRows.Block058.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove94 v12812/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove127 v13121/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove163;v09586/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove58 v09967/EN.Certificate\
    .ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove94 v12766/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove129 v13075\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove16\
    5;v06263/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove65 v08719/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove98 v09099/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove135 v12030/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove171;v06214/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove65 v08663/EN.Certificate.ReplayGluingRows.Block058.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove98 v09094/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove135 v12025/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove171;v06270/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove65 v08726/EN.Certificate.Rep\
    layGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove98 v09118/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove135 v12049/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove171;v0\
    6277/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve65 v08754/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove98 v09105/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove135 v12056/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove171;v06291/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove65 v08740/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove98 v09118/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove137 v12049/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove173"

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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template9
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template9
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template9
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template9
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
    ";;;;;v01430 v02260;v02751 v03076;v02751 v02979;v02607 v02903;v02696 v03000;v07616 v07815 v1033\
    3 v10558;v07616 v07854 v10392 v10691;v07588 v07775 v10347 v10600;v07616 v07815 v10300 v10509;v\
    09593 v12582 v10016 v12728;v09586 v12578 v09967 v12724;v09527 v12538 v09841 v12632;v09607 v125\
    73 v10037 v12717;v09560 v12559 v09932 v12696;v05637 v06578 v08431 v09021;v05532 v06452 v08385 \
    v08963;v05609 v06543 v08411 v08995;v05658 v06627 v08472 v09082;v05672 v06641 v08458 v09068;v09\
    560 v10002 v12773 v13082;v09548 v09918 v12766 v13075;v09513 v09827 v12780 v13089;v09541 v0998\
    8 v12789 v13098;v09553 v09953 v12785 v13094;v06319 v08789 v09135 v12072;v06242 v08698 v09118 v\
    12049;v06347 v08824 v09161 v12114;v06368 v08894 v09147 v12125;v06389 v08873 v09173 v12120"

/-- The serialization and relabeling witnesses for row 005 from column 000. -/
noncomputable def Row005From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;v01430/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove11 v02260/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove25;v02751/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove13 v03076/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove28;v02751/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove14 v02979/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove27;v02607/EN.Certificate.ReplayGluingRows.Block058\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove13 v02903/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove28;v02696/EN.Certificate.ReplayGluin\
    gRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove14 v03000/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove28;v07616/EN.Certifica\
    te.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove40 v07815/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove75 v1033\
    3/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove1\
    09 v10558/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove147;v07616/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove41 v07854/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove76 v10392/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove110 v10691/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove147;v07588/EN.Certificate.ReplayGluingRows.Block058.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove40 v07775/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove75 v10347/EN.Certificate.ReplayGluingRows.\
    Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove110 v10600/EN.Certificate.ReplayGlu\
    ingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove147;v07616/EN.Certificate.R\
    eplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove42 v07815/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove76 v10300/EN\
    .Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v\
    10509/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
    ove147;v09593/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove45 v12582/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove79 v10016/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove113 v12728/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove150;v09586/EN.Certificate.ReplayGluingRows.Block058.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove46 v12578/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove79 v09967/EN.Certificate.ReplayGluingRows.Bloc\
    k058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove113 v12724/EN.Certificate.ReplayGluingR\
    ows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove151;v09527/EN.Certificate.Repla\
    yGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove46 v12538/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove81 v09841/EN.Cer\
    tificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove113 v1263\
    2/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove1\
    51;v09607/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove45 v12573/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove78 v10037/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove113 v12717/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove150;v09560/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove46 v12559/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove78 v09932/EN.Certificate.ReplayGluingRows.Block058\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove113 v12696/EN.Certificate.ReplayGluingRows.\
    Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove151;v05637/EN.Certificate.ReplayGlu\
    ingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove53 v06578/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove86 v08431/EN.Certifi\
    cate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove120 v09021/EN\
    .Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove155;v\
    05532/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove53 v06452/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove86 v08385/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove121 v08963/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove156;v05609/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove53 v06543/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove86 v08411/EN.Certificate.ReplayGluingRows.Block058.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove120 v08995/EN.Certificate.ReplayGluingRows.Bloc\
    k058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove155;v05658/EN.Certificate.ReplayGluingR\
    ows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove53 v06627/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove86 v08472/EN.Certificate\
    .ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove120 v09082/EN.Cer\
    tificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove155;v0567\
    2/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove5\
    3 v06641/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove86 v08458/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove121 v09068/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0001.maskMove156;v09560/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove57 v10002/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove94 v12773/EN.Certificate.ReplayGluingRows.Block058.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove127 v13082/EN.Certificate.ReplayGluingRows.Block058\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove163;v09548/EN.Certificate.ReplayGluingRows.\
    Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v09918/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove94 v12766/EN.Certificate.Rep\
    layGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove127 v13075/EN.Certifi\
    cate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove163;v09513/EN\
    .Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v0\
    9827/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve94 v12780/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove127 v13089/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove163;v09541/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove57 v09988/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove94 v12789/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove127 v13098/EN.Certificate.ReplayGluingRows.Block058.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove163;v09553/EN.Certificate.ReplayGluingRows.Bloc\
    k058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v09953/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove94 v12785/EN.Certificate.ReplayG\
    luingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove127 v13094/EN.Certificate\
    .ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove163;v06319/EN.Cer\
    tificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove65 v08789\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove9\
    8 v09135/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove135 v12072/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove171;v06242/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove65 v08698/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove98 v09118/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove136 v12049/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove172;v06347/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove65 v08824/EN.Certificate.ReplayGluingRows.\
    Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove98 v09161/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove135 v12114/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove171;v06368/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove65 v08894/EN\
    .Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove98 v0\
    9147/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve135 v12125/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove171;v06389/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove65 v08873/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove98 v09173/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove135 v12120/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove171"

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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template9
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template9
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template9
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template9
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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

end EN.Certificate.ReplayGluingRows.Block058.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block058.Rows000From000

open EN.Certificate.ReplayGluingRows.Block058
    EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 006 starting at column 000. -/
noncomputable def Row006From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;v03262 v03508;v03197 v03443;v03197 v03443;v03246 v03492;v10293 v10516 v11216 v11441;v103\
    80 v10712 v11250 v11475;v10326 v10607 v11236 v11461;v10340 v10565 v11223 v11448;v12826 v13024 \
    v13135 v13383;v12789 v13017 v13098 v13376;v12789 v13017 v13098 v13376;v12822 v12998 v13131 v13\
    357;v12812 v12979 v13121 v13338;v09666 v10247 v10684 v10917;v09624 v10226 v10635 v10884;v0967\
    3 v10254 v10663 v10898;v09678 v10259 v10698 v10924;v09685 v10264 v10691 v10910;v12566 v12735 v\
    12985 v13344;v12549 v12703 v12966 v13325;v12538 v12639 v12991 v13350;v12578 v12742 v12998 v133\
    57;v12582 v12728 v12991 v13350;v12566 v12735 v12985 v13344;v12549 v12703 v12966 v13325;v12538 \
    v12639 v12991 v13350;v12578 v12742 v12998 v13357;v12582 v12728 v12991 v13350"

/-- The serialization and relabeling witnesses for row 006 from column 000. -/
noncomputable def Row006From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;v03262/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove15 v03508/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove29;v03197/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove16 v03443/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove30;v03197/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove18 v03443/EN.Certificate.ReplayGluingRows.Block058.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove32;v03246/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove16 v03492/EN.Certificate.ReplayGluingRows.\
    Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove30;v10293/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove43 v10516/EN.Certificate.Rep\
    layGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove77 v11216/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove111 v11441/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove148;v1\
    0380/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve43 v10712/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove77 v11250/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove111 v11475/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove148;v10326/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove43 v10607/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove77 v11236/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove111 v11461/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove148;v10340/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove44 v10565/EN.Certificate.ReplayG\
    luingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove77 v11223/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove112 v11448/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove149;v12826\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove4\
    7 v13024/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove82 v13135/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove114 v13383/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0001.maskMove152;v12789/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove47 v13017/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove82 v13098/EN.Certificate.ReplayGluingRows.Block058.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove114 v13376/EN.Certificate.ReplayGluingRows.Block058\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove152;v12789/EN.Certificate.ReplayGluingRows.\
    Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove49 v13017/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove83 v13098/EN.Certificate.Rep\
    layGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v13376/EN.Certifi\
    cate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove153;v12822/EN\
    .Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove47 v1\
    2998/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve82 v13131/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove114 v13357/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove152;v12812/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove47 v12979/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove82 v13121/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove114 v13338/EN.Certificate.ReplayGluingRows.Block058.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove152;v09666/EN.Certificate.ReplayGluingRows.Bloc\
    k058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove54 v10247/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove89 v10684/EN.Certificate.ReplayG\
    luingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove122 v10917/EN.Certificate\
    .ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove158;v09624/EN.Cer\
    tificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove54 v10226\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove8\
    9 v10635/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove122 v10884/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove158;v09673/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove55 v10254/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove91 v10663/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove122 v10898/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove158;v09678/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove54 v10259/EN.Certificate.ReplayGluingRows.\
    Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove87 v10698/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove122 v10924/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove158;v09685/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove54 v10264/EN\
    .Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove89 v1\
    0691/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve122 v10910/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove157;v12566/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove59 v12735/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove95 v12985/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove130 v13344/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove166;v12549/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove59 v12703/EN.Certificate.ReplayGluingRows.Bloc\
    k058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove96 v12966/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove130 v13325/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove166;v12538/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove61 v12639/EN.Cer\
    tificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove96 v12991\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove13\
    0 v13350/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove166;v12578/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove59 v12742/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove95 v12998/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove130 v13357/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove166;v12582/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove59 v12728/EN.Certificate.ReplayGluingRows.Block058\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove96 v12991/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove131 v13350/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove167;v12566/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove68 v12735/EN.Certifi\
    cate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove100 v12985/EN\
    .Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove139 v\
    13344/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
    ove175;v12549/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove68 v12703/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove99 v12966/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove139 v13325/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove175;v12538/EN.Certificate.ReplayGluingRows.Block058.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove66 v12639/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove99 v12991/EN.Certificate.ReplayGluingRows.Bloc\
    k058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove139 v13350/EN.Certificate.ReplayGluingR\
    ows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove175;v12578/EN.Certificate.Repla\
    yGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove68 v12742/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove100 v12998/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove139 v133\
    57/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    175;v12582/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove68 v12728/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove99 v12991/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove140 v13350/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove176"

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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
    ";;;;;;;v03147 v03393;v03163 v03409;v03176 v03422;v10293 v10502 v11135 v11360;v10392 v1067\
      7 v11163 v11388;v10340 v10593 v11149 v11374;v10326 v10551 v11142 v11367;v12789 v12922 v1\
      3098 v13281;v12780 v12908 v13089 v13267;v12785 v12915 v13094 v13274;v12773 v12901 v1308\
      2 v13260;v12766 v12894 v13075 v13253;v09699 v10271 v10600 v10865;v09659 v10240 v10586 v1\
      0837;v09685 v10264 v10593 v10858;v09725 v10264 v10614 v10851;v09739 v10259 v10607 v10844\
      \x3bv12528 v12621 v12855 v13170;v12521 v12614 v12849 v13164;v12535 v12628 v12861 v13176;\
      v12538 v12639 v12868 v13183;v12538 v12632 v12861 v13176;v12573 v12717 v12941 v13300;v125\
      59 v12696 v12935 v13294;v12538 v12632 v12947 v13306;v12582 v12728 v12954 v13313;v12578 v\
      12724 v12947 v13306"

/-- The serialization and relabeling witnesses for row 007 from column 000. -/
noncomputable def Row007From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;v03147/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove15 v03393/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove29;v03163/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove15 v03409/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove29;v03176/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove15 v03422/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove29;v10293/EN.Certificate.ReplayGluingRows.Block0\
    58.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove44 v10502/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove77 v11135/EN.Certificate.ReplayGlu\
    ingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove111 v11360/EN.Certificate.R\
    eplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove148;v10392/EN.Certi\
    ficate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove44 v10677/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove77 v\
    11163/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove111 v11388/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove148;v10340/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0000.maskMove43 v10593/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove77 v11149/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove111 v11374/EN.Certificate.ReplayGluingRows.Block058.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0001.maskMove148;v10326/EN.Certificate.ReplayGluingRows.Block058.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove44 v10551/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove77 v11142/EN.Certificate.ReplayGluingR\
    ows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove111 v11367/EN.Certificate.Repla\
    yGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove148;v12789/EN.Certifica\
    te.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove48 v12922/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove82 v1309\
    8/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove1\
    15 v13281/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove152;v12780/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove47 v12908/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove82 v13089/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove114 v13267/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove152;v12785/EN.Certificate.ReplayGluingRows.Block058.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove49 v12915/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove82 v13094/EN.Certificate.ReplayGluingRows.\
    Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v13274/EN.Certificate.ReplayGlu\
    ingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove152;v12773/EN.Certificate.R\
    eplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove48 v12901/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove82 v13082/EN\
    .Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove115 v\
    13260/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
    ove152;v12766/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove48 v12894/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove82 v13075/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove115 v13253/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove152;v09699/EN.Certificate.ReplayGluingRows.Block058.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove54 v10271/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove90 v10600/EN.Certificate.ReplayGluingRows.Bloc\
    k058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove122 v10865/EN.Certificate.ReplayGluingR\
    ows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove157;v09659/EN.Certificate.Repla\
    yGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove54 v10240/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove87 v10586/EN.Cer\
    tificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove122 v1083\
    7/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove1\
    57;v09685/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove55 v10264/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove91 v10593/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove122 v10858/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove157;v09725/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove54 v10264/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove90 v10614/EN.Certificate.ReplayGluingRows.Block058\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove122 v10851/EN.Certificate.ReplayGluingRows.\
    Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove157;v09739/EN.Certificate.ReplayGlu\
    ingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove55 v10259/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove90 v10607/EN.Certifi\
    cate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove122 v10844/EN\
    .Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove157;v\
    12528/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove59 v12621/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove95 v12855/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove130 v13170/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove166;v12521/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove59 v12614/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove95 v12849/EN.Certificate.ReplayGluingRows.Block058.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove130 v13164/EN.Certificate.ReplayGluingRows.Bloc\
    k058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove166;v12535/EN.Certificate.ReplayGluingR\
    ows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove60 v12628/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove95 v12861/EN.Certificate\
    .ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove130 v13176/EN.Cer\
    tificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove166;v1253\
    8/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove5\
    9 v12639/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove95 v12868/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0001.maskMove130 v13183/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0001.maskMove166;v12538/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove60 v12632/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove95 v12861/EN.Certificate.ReplayGluingRows.Block058.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove131 v13176/EN.Certificate.ReplayGluingRows.Block058\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove167;v12573/EN.Certificate.ReplayGluingRows.\
    Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove69 v12717/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove100 v12941/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove139 v13300/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove175;v12559/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove68 v\
    12696/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove99 v12935/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove139 v13294/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove175;v12538/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove67 v12632/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove99 v12947/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove139 v13306/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove175;v12582/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove69 v12728/EN.Certificate.ReplayGluingR\
    ows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove100 v12954/EN.Certificate.Repla\
    yGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove139 v13313/EN.Certifica\
    te.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove175;v12578/EN.C\
    ertificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove69 v127\
    24/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    100 v12947/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove140 v13306/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove176"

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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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

end EN.Certificate.ReplayGluingRows.Block058.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block058.Rows008From000

open EN.Certificate.ReplayGluingRows.Block058
    EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 008 starting at column 000. -/
noncomputable def Row008From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;v03147 v03393;v03176 v03422;v10288 v10495 v11095 v11320;v10366 v10649 v11108 v11333;v1\
    0319 v10586 v11102 v11327;v10319 v10544 v11095 v11320;v12789 v12922 v13098 v13281;v12785 v1291\
    5 v13094 v13274;v12780 v12908 v13089 v13267;v12773 v12901 v13082 v13260;v12766 v12894 v13075 v\
    13253;v09631 v10233 v10453 v10773;v09619 v10221 v10439 v10759;v09624 v10226 v10446 v10766;v096\
    52 v10240 v10467 v10787;v09659 v10240 v10460 v10780;v12573 v12717 v12941 v13300;v12559 v12696 \
    v12935 v13294;v12538 v12632 v12947 v13306;v12582 v12728 v12954 v13313;v12578 v12724 v12947 v13\
    306;v12528 v12621 v12855 v13170;v12521 v12614 v12849 v13164;v12535 v12628 v12861 v13176;v1253\
    8 v12639 v12868 v13183;v12538 v12632 v12861 v13176"

/-- The serialization and relabeling witnesses for row 008 from column 000. -/
noncomputable def Row008From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;v03147/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    000.maskMove17 v03393/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0000.maskMove31;v03176/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove17 v03422/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove31;v10288/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove44 v10495/EN.Certificate.ReplayGluingRows.Block058.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove77 v11095/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove111 v11320/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove148;v10366/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove43 v10649/EN.Certificate\
    .ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove77 v11108/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove112 v11333\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove14\
    9;v10319/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove43 v10586/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove77 v11102/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove111 v11327/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove148;v10319/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove44 v10544/EN.Certificate.ReplayGluingRows.Block058.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove77 v11095/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove112 v11320/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove149;v12789/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove50 v12922/EN.Certificate.Rep\
    layGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove83 v13098/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove117 v13281/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove153;v1\
    2785/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve47 v12915/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove83 v13094/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove114 v13274/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove153;v12780/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove49 v12908/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove83 v13089/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v13267/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove153;v12773/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove50 v12901/EN.Certificate.ReplayG\
    luingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove83 v13082/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove117 v13260/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove153;v12766\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove5\
    0 v12894/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove83 v13075/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove117 v13253/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0001.maskMove153;v09631/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove55 v10233/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove91 v10453/EN.Certificate.ReplayGluingRows.Block058.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove122 v10773/EN.Certificate.ReplayGluingRows.Block058\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove158;v09619/EN.Certificate.ReplayGluingRows.\
    Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove55 v10221/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove91 v10439/EN.Certificate.Rep\
    layGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove122 v10759/EN.Certifi\
    cate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove158;v09624/EN\
    .Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove55 v1\
    0226/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve91 v10446/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove122 v10766/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove158;v09652/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove55 v10240/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove91 v10467/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove122 v10787/EN.Certificate.ReplayGluingRows.Block058.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove158;v09659/EN.Certificate.ReplayGluingRows.Bloc\
    k058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove55 v10240/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove92 v10460/EN.Certificate.ReplayG\
    luingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove122 v10780/EN.Certificate\
    .ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove158;v12573/EN.Cer\
    tificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove60 v12717\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove9\
    5 v12941/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove130 v13300/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove166;v12559/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove59 v12696/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove96 v12935/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove130 v13294/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove166;v12538/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove62 v12632/EN.Certificate.ReplayGluingRows.\
    Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove96 v12947/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove130 v13306/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove166;v12582/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove60 v12728/EN\
    .Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove95 v1\
    2954/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve130 v13313/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove166;v12578/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove60 v12724/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove95 v12947/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove131 v13306/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove167;v12528/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove68 v12621/EN.Certificate.ReplayGluingRows.Bloc\
    k058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove100 v12855/EN.Certificate.ReplayGluingR\
    ows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove139 v13170/EN.Certificate.Repla\
    yGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove175;v12521/EN.Certifica\
    te.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove68 v12614/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove100 v128\
    49/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    139 v13164/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove175;v12535/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove69 v12628/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove100 v12861/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0001.maskMove139 v13176/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0001.maskMove175;v12538/EN.Certificate.ReplayGluingRows.Block058.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove68 v12639/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove100 v12868/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove139 v13183/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove175;v12538/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove69 v12632/EN.Cer\
    tificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove100 v1286\
    1/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove1\
    40 v13176/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove176"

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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
    ";;;;;;;;;v03234 v03480;v10300 v10509 v11176 v11401;v10406 v10698 v11189 v11414;v10347 v10\
      600 v11183 v11408;v10333 v10558 v11176 v11401;v12812 v12954 v13121 v13313;v12766 v12947 \
      v13075 v13306;v12766 v12947 v13075 v13306;v12806 v12941 v13115 v13300;v12802 v12935 v131\
      11 v13294;v09692 v10264 v10558 v10851;v09652 v10240 v10544 v10837;v09678 v10259 v10551 v\
      10844;v09720 v10271 v10572 v10865;v09725 v10264 v10565 v10858;v12559 v12689 v12901 v1326\
      0;v12556 v12685 v12894 v13253;v12521 v12614 v12908 v13267;v12549 v12703 v12922 v13281;v1\
      2559 v12696 v12915 v13274;v12559 v12689 v12901 v13260;v12556 v12685 v12894 v13253;v1252\
      1 v12614 v12908 v13267;v12549 v12703 v12922 v13281;v12559 v12696 v12915 v13274"

/-- The serialization and relabeling witnesses for row 009 from column 000. -/
noncomputable def Row009From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;v03234/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove15 v03480/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove29;v10300/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove44 v10509/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove77 v11176/EN.Certificate.ReplayGluingRows.Block058.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove111 v11401/EN.Certificate.ReplayGluingRows.Block058.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove148;v10406/EN.Certificate.ReplayGluingRows.Bl\
    ock058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove44 v10698/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove77 v11189/EN.Certificate.Repla\
    yGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove112 v11414/EN.Certifica\
    te.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove149;v10347/EN.C\
    ertificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove43 v106\
    00/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    77 v11183/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove111 v11408/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0001.maskMove148;v10333/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove44 v10558/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove77 v11176/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove112 v11401/EN.Certificate.ReplayGluingRows.Block058.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove149;v12812/EN.Certificate.ReplayGluingRows.Block0\
    58.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove48 v12954/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove82 v13121/EN.Certificate.ReplayGlu\
    ingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove115 v13313/EN.Certificate.R\
    eplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove152;v12766/EN.Certi\
    ficate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove47 v12947/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove82 v\
    13075/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove114 v13306/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove152;v12766/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0000.maskMove49 v12947/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove83 v13075/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove116 v13306/EN.Certificate.ReplayGluingRows.Block058.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0001.maskMove153;v12806/EN.Certificate.ReplayGluingRows.Block058.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove48 v12941/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove82 v13115/EN.Certificate.ReplayGluingR\
    ows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove115 v13300/EN.Certificate.Repla\
    yGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove152;v12802/EN.Certifica\
    te.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove47 v12935/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove82 v1311\
    1/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove1\
    14 v13294/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove152;v09692/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove54 v10264/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove92 v10558/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove122 v10851/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove158;v09652/EN.Certificate.ReplayGluingRows.Block058.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove54 v10240/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove89 v10544/EN.Certificate.ReplayGluingRows.\
    Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove122 v10837/EN.Certificate.ReplayGlu\
    ingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove158;v09678/EN.Certificate.R\
    eplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove55 v10259/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove92 v10551/EN\
    .Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove122 v\
    10844/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
    ove158;v09720/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove55 v10271/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove92 v10572/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove122 v10865/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove158;v09725/EN.Certificate.ReplayGluingRows.Block058.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove55 v10264/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove88 v10565/EN.Certificate.ReplayGluingRows.Bloc\
    k058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove122 v10858/EN.Certificate.ReplayGluingR\
    ows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove158;v12559/EN.Certificate.Repla\
    yGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove60 v12689/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove95 v12901/EN.Cer\
    tificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove130 v1326\
    0/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove1\
    66;v12556/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove60 v12685/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove95 v12894/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0001.maskMove130 v13253/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove166;v12521/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove61 v12614/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove96 v12908/EN.Certificate.ReplayGluingRows.Block058\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove130 v13267/EN.Certificate.ReplayGluingRows.\
    Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove166;v12549/EN.Certificate.ReplayGlu\
    ingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove61 v12703/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove95 v12922/EN.Certifi\
    cate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove130 v13281/EN\
    .Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove166;v\
    12559/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove61 v12696/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove95 v12915/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove130 v13274/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove166;v12559/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove69 v12689/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove100 v12901/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove139 v13260/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove175;v12556/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove69 v12685/EN.Certificate.Repla\
    yGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove100 v12894/EN.Certifica\
    te.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove139 v13253/EN.C\
    ertificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove175;v12\
    521/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
    e66 v12614/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove99 v12908/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0001.maskMove139 v13267/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0001.maskMove175;v12549/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove66 v12703/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove100 v12922/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove139 v13281/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove175;v12559/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove66 v12696/EN.Certificate.ReplayG\
    luingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove100 v12915/EN.Certificate\
    .ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove139 v13274/EN.Cer\
    tificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove175"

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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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

end EN.Certificate.ReplayGluingRows.Block058.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block058.Rows008From000

open EN.Certificate.ReplayGluingRows.Block058
    EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 010 starting at column 000. -/
noncomputable def Row010From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;v21092 v21109 v21170 v21199 v21170 v21199 v21389 v21406 v33317 v33355 v33542 v3\
      3620 v33542 v33620 v34405 v34443;v21093 v21113 v21171 v21203 v21184 v21221 v21393 v2141\
      0 v33319 v33357 v33544 v33622 v33566 v33644 v34407 v34445;v21094 v21111 v21172 v21201 v2\
      1177 v21212 v21391 v21408 v33318 v33356 v33543 v33621 v33550 v33628 v34406 v34444;v2109\
      3 v21110 v21171 v21200 v21175 v21207 v21390 v21407 v33309 v33347 v33541 v33619 v33533 v3\
      3611 v34397 v34435;v28437 v28547 v28668 v28800 v33312 v33350 v33536 v33614 v34954 v3527\
      1 v34996 v35322 v39143 v39221 v39299 v39390;v28441 v28551 v28672 v28804 v33314 v33352 v3\
      3538 v33616 v34943 v35269 v34985 v35320 v39141 v39219 v39297 v39388;v28436 v28546 v2866\
      7 v28799 v33311 v33349 v33535 v33613 v34931 v35267 v34973 v35318 v39139 v39217 v39295 v3\
      9386;v28440 v28550 v28671 v28803 v33310 v33348 v33534 v33612 v34956 v35273 v34998 v3532\
      4 v39138 v39216 v39294 v39385;v28439 v28549 v28670 v28802 v33308 v33346 v33532 v33610 v3\
      4937 v35268 v34979 v35319 v39136 v39214 v39292 v39383;v20151 v20430 v20482 v20578 v2112\
      1 v21163 v21288 v21326 v29105 v29237 v29381 v29537 v31746 v31800 v31912 v31957;v20139 v2\
      0419 v20480 v20576 v21105 v21140 v21284 v21322 v29102 v29234 v29378 v29534 v31740 v3179\
      4 v31908 v31953;v20145 v20425 v20481 v20577 v21126 v21164 v21287 v21325 v29103 v29235 v2\
      9379 v29535 v31745 v31799 v31911 v31956;v20161 v20433 v20485 v20581 v21120 v21153 v2128\
      6 v21324 v29107 v29239 v29383 v29539 v31743 v31797 v31910 v31955;v20162 v20432 v20484 v2\
      0580 v21125 v21150 v21285 v21323 v29106 v29238 v29382 v29538 v31742 v31796 v31909 v31954\
      \x3bv32138 v32231 v32343 v32439 v33096 v35038 v35467 v35491 v33316 v39162 v39125 v40931 \
      v33564 v39318 v40392 v41529;v32129 v32235 v32346 v32442 v33086 v35027 v35465 v35489 v333\
      06 v39154 v39124 v40929 v33557 v39310 v40391 v41524;v32140 v32233 v32345 v32441 v33099 v\
      35015 v35460 v35484 v33320 v39163 v39133 v40930 v33565 v39319 v40397 v41525;v32141 v3223\
      6 v32347 v32443 v33100 v35040 v35469 v35493 v33319 v39167 v39129 v40928 v33566 v39323 v4\
      0393 v41527;v32141 v32234 v32345 v32441 v33102 v35021 v35460 v35484 v33322 v39165 v3913\
      1 v40926 v33568 v39321 v40395 v41506;v23657 v23707 v23787 v23855 v32609 v32741 v32874 v3\
      2990 v33324 v33551 v33407 v33707 v39147 v39303 v39472 v39654;v23651 v23706 v23786 v2385\
      4 v32607 v32739 v32872 v32988 v33310 v33549 v33405 v33705 v39145 v39301 v39470 v39652;v2\
      3659 v23709 v23789 v23857 v32610 v32742 v32875 v32991 v33328 v33555 v33411 v33711 v3915\
      0 v39306 v39475 v39657;v23661 v23711 v23790 v23858 v32613 v32745 v32877 v32993 v33326 v3\
      3553 v33409 v33709 v39152 v39308 v39477 v39659;v23660 v23710 v23789 v23857 v32611 v3274\
      3 v32875 v32991 v33325 v33552 v33408 v33708 v39148 v39304 v39473 v39655"

/-- Consecutive entries of Row010From000Witnesses, part 0. -/
noncomputable def Row010From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;v21092/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Par\
    t0001.maskMove181 v21109/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove213 v21170/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove242 v21199/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove273 v21170/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove304 v21199/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v21389/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove346 v21406/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove400 v33317/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v33355/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove483 v335\
    42/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    509 v33620/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove531 v33542/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove557 v33620/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove577 v34405/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove600 v34443/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0005.maskMove648;v21093/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove179 v21113/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove213 v21171/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v21203/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove273 v21184/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove304 v21221/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v2\
    1393/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve347 v21410/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove401 v33319/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove453 v33357/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove483 v33544/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove509 v33622/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove531 v33566/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove557 v33644/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove577 v34407/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove601 v34445/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove649;v21094/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove181 v21111/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove213 \
    v21172/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move242 v21201/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove273 v21177/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove303 v21212/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove326 v21391/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove346 v21408/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove400 v33318/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v33356/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove483 v33543/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove509 v33621/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove531 v33550/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove557 v33628\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove57\
    7 v34406/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove600 v34444/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0005.maskMove648;v21093/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove181 v21110/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove213 v21171/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove242 v21200/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove273 v21175/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove304 v21207/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v21390/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove347 v21407/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove401 v33309/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove454 v333\
    47/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    484 v33541/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove509 v33619/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove531 v33533/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove557 v33611/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove577 v34397/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove603 v34435/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0005.maskMove651;v28437/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove183 v28547/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove215 v28668/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove245 v28800/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v33312/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove308 v3\
    3350/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve329 v33536/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove353 v33614/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove407 v34954/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove455 v35271/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove485 v34996/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove510 v35322/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove532 v39143/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove558 v39221/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove578 v39299/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove604 v39390/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove652;v28441/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove183 \
    v28551/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move215 v28672/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove245 v28804/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove275 v33314/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove308 v33352/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove329 v33538/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove353 v33616/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove407 v34943/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove455 v35269/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove485 v34985/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove510 v35320/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove532 v39141\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove55\
    8 v39219/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove578 v39297/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove604 v39388/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0005.maskMove652;v28436/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove183 v28546/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove215 v28667/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove245 v28799/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v33311/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove308 v33349/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove329 v33535/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove353 v33613/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove407 v349\
    31/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    455 v35267/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove485 v34973/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove510 v35318/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove532 v39139/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove558 v39217/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove578 v39295/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove604 v39386/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove652;v28440/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove183 v28550/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove215 v28671/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove245 v28803/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v3\
    3310/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve308 v33348/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove329 v33534/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove353 v33612/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove407 v34956/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove455 v35273/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove485 v34998/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove510 v35324/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove532 v39138/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove558 v39216/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove578 v39294/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove604 v39385/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove652;\
    v28439/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move183 v28549/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove215 v28670/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove245 v28802/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove275 v33308/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove308 v33346/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove329 v33532/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove353 v33610/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove407 v34937/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove455 v35268/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove485 v34979/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove510 v35319\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove53\
    2 v39136/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove558 v39214/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove578 v39292/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove604 v39383/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0005.maskMove652;v20151/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove188 v20430/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove221 v20482/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v20578/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 v21121/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove312 v21163/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove333 v21288/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove361 v213\
    26/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    416 v29105/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove461 v29237/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove491 v29381/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove514 v29537/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove536 v31746/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove561 v31800/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove581 v31912/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove612 v31957/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove661"

/-- Consecutive entries of Row010From000Witnesses, part 1. -/
noncomputable def Row010From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v20139/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove188 v20419/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove220 v20480/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v2\
    0576/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve278 v21105/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove311 v21140/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove332 v21284/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove361 v21322/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove416 v29102/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove461 v29234/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove491 v29378/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove514 v29534/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove536 v31740/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove561 v31794/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove581 v31908/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove612 \
    v31953/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.mask\
    Move661;v20145/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove188 v20425/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove220 v20481/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove248 v20577/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove278 v21126/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove312 v21164/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove333 v21287/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove362 v21325/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove417 v29103/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove461 v29235/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove491 v29379\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove51\
    4 v29535/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove536 v31745/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove561 v31799/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove581 v31911/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove613 v31956/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0005.maskMove662;v20161/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove188 v20433/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove221 v20485/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v20581/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 v21120/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove311 v21153/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove332 v212\
    86/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    361 v21324/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove416 v29107/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove461 v29239/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove491 v29383/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove514 v29539/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove536 v31743/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove561 v31797/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove581 v31910/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove612 v31955/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove661;v20162/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove188 v20432/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove221 v2\
    0484/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve248 v20580/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove278 v21125/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove311 v21150/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove333 v21285/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove362 v21323/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove417 v29106/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove461 v29238/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove491 v29382/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove514 v29538/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove536 v31742/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove561 v31796/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove581 \
    v31909/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move613 v31954/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    005.maskMove662;v32138/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove194 v32231/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove228 v32343/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove252 v32439/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove282 v33096/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove316 v35038/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove336 v35467/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove370 v35491/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove423 v33316/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove465 v39162\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove49\
    5 v39125/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove518 v40931/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove542 v33564/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove565 v39318/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove584 v40392/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove621 v41529/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0005.maskMove669;v32129/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove194 v32235/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove228 v32346/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v32442/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove282 v33086/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove316 v350\
    27/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    336 v35465/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove370 v35489/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove423 v33306/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove465 v39154/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove495 v39124/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove518 v40929/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove542 v33557/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove565 v39310/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove584 v40391/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove621 v41524/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove669;v32140/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove194 v3\
    2233/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve228 v32345/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove252 v32441/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove282 v33099/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove316 v35015/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove336 v35460/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove371 v35484/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove424 v33320/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove465 v39163/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove495 v39133/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove518 v40930/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove542 v33565/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove565 \
    v39319/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move584 v40397/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove621 v41525/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0005.maskMove669;v32141/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove194 v32236/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove228 v32347/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v32443/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove282 v33100/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove316 v35040/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove336 v35469/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove370 v35493/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove423 v33319\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove46\
    5 v39167/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove495 v39129/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove518 v40928/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove542 v33566/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove565 v39323/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove584 v40393/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove621 v41527/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove669;v32141/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove195 v32234/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove228 v32345/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v32441/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove283 v331\
    02/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    316 v35021/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove336 v35460/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove372 v35484/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove425 v33322/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove465 v39165/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove495 v39131/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove518 v40926/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove542 v33568/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove565 v39321/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove584 v40395/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove621 v41506/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove670;v2\
    3657/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve201 v23707/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove231 v23787/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove260 v23855/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove290 v32609/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove320 v32741/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v32874/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove380 v32990/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove433 v33324/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove473 v33551/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove499 v33407/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove522 v33707/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove547 \
    v39147/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move568 v39303/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove589 v39472/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove625 v39654/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0005.maskMove674"

/-- Consecutive entries of Row010From000Witnesses, part 2. -/
noncomputable def Row010From000WitnessesChunk2 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v23651/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove200 v23706/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove231 v23786/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove260 v23854/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove290 v32607/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove320 v32739/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v32872/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove380 v32988\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove43\
    3 v33310/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove472 v33549/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove499 v33405/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove522 v33705/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove547 v39145/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove568 v39301/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove589 v39470/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove625 v39652/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove674;v23659/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove201 v23709/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove231 v23789/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove260 v238\
    57/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    290 v32610/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove320 v32742/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove340 v32875/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove380 v32991/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove433 v33328/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove473 v33555/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove499 v33411/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove522 v33711/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove547 v39150/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove568 v39306/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove589 v39475/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove625 v3\
    9657/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMo\
    ve674;v23661/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove201 v23711/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove231 v23790/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove260 v23858/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove290 v32613/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove320 v32745/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v32877/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove380 v32993/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove433 v33326/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove473 v33553/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove499 v33409/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove522 \
    v33709/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move547 v39152/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove568 v39308/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove589 v39477/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove625 v39659/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0005.maskMove674;v23660/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove201 v23710/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove231 v23789/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove261 v23857/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v32611/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove320 v32743/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v32875\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove38\
    1 v32991/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove434 v33325/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove473 v33552/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove499 v33408/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove522 v33708/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove547 v39148/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove568 v39304/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove589 v39473/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove625 v39655/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove674"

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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
    ";;;;;;;;;;;v21096 v21130 v21181 v21227 v21181 v21227 v21398 v21415 v33330 v33368 v33575 v3365\
    3 v33575 v33653 v34416 v34454;v21097 v21125 v21186 v21224 v21175 v21214 v21396 v21413 v33325 v\
    33363 v33571 v33649 v33552 v33630 v34412 v34450;v21098 v21120 v21184 v21221 v21177 v21209 v213\
    93 v21410 v33311 v33349 v33560 v33638 v33535 v33613 v34400 v34438;v28464 v28574 v28695 v28827 \
    v33331 v33369 v33579 v33657 v34958 v35289 v35000 v35340 v39187 v39265 v39343 v39434;v28471 v28\
    581 v28702 v28834 v33334 v33372 v33582 v33660 v34946 v35286 v34988 v35337 v39184 v39262 v3934\
    0 v39431;v28459 v28569 v28690 v28822 v33331 v33369 v33576 v33654 v34932 v35277 v34974 v35328 v\
    39177 v39255 v39333 v39424;v28470 v28580 v28701 v28833 v33327 v33365 v33572 v33650 v34959 v352\
    90 v35001 v35341 v39172 v39250 v39328 v39419;v28469 v28579 v28700 v28832 v33313 v33351 v33561 \
    v33639 v34938 v35281 v34980 v35332 v39159 v39237 v39315 v39406;v20149 v20429 v20496 v20592 v21\
    107 v21156 v21294 v21349 v29123 v29255 v29399 v29555 v31755 v31839 v31920 v31985;v20137 v2041\
    6 v20488 v20584 v21101 v21136 v21290 v21336 v29111 v29243 v29387 v29543 v31749 v31815 v31915 v\
    31969;v20143 v20423 v20492 v20588 v21108 v21157 v21293 v21348 v29117 v29249 v29393 v29549 v317\
    54 v31838 v31919 v31984;v20153 v20432 v20498 v20594 v21110 v21149 v21297 v21345 v29125 v29257 \
    v29401 v29557 v31758 v31833 v31923 v31980;v20154 v20433 v20497 v20593 v21111 v21152 v21296 v21\
    342 v29124 v29256 v29400 v29556 v31757 v31828 v31922 v31976;v32144 v32245 v32355 v32451 v3310\
    4 v35042 v35471 v35495 v33324 v39147 v39147 v40953 v33551 v39303 v40386 v41544;v32132 v32253 v\
    32361 v32457 v33090 v35030 v35468 v35492 v33310 v39145 v39138 v40946 v33549 v39301 v40385 v415\
    28;v32149 v32251 v32360 v32456 v33105 v35016 v35461 v35485 v33325 v39148 v39173 v40950 v33552 \
    v39304 v40389 v41534;v32150 v32254 v32362 v32458 v33106 v35043 v35472 v35496 v33326 v39152 v39\
    169 v40951 v33553 v39308 v40387 v41541;v32150 v32252 v32360 v32456 v33108 v35022 v35461 v3548\
    5 v33328 v39150 v39171 v40941 v33555 v39306 v40388 v41510;v23656 v23718 v23796 v23864 v32622 v\
    32754 v32885 v33001 v33316 v33564 v33420 v33720 v39162 v39318 v39487 v39669;v23649 v23713 v237\
    92 v23860 v32615 v32747 v32879 v32995 v33306 v33557 v33413 v33713 v39154 v39310 v39479 v39661;\
    v23659 v23719 v23797 v23865 v32623 v32755 v32886 v33002 v33322 v33568 v33424 v33724 v39165 v39\
    321 v39490 v39672;v23660 v23721 v23798 v23866 v32626 v32758 v32888 v33004 v33319 v33566 v3342\
    2 v33722 v39167 v39323 v39492 v39674;v23661 v23720 v23797 v23865 v32624 v32756 v32886 v33002 v\
    33320 v33565 v33421 v33721 v39163 v39319 v39488 v39670"

/-- Consecutive entries of Row011From000Witnesses, part 0. -/
noncomputable def Row011From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;v21096/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMove\
    s.Pa\
    rt0001.maskMove177 v21130/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0001.maskMove213 v21181/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0001.maskMove243 v21227/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0002.maskMove274 v21181/EN.Certificate.ReplayGluingRows.Block058.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0002.maskMove305 v21227/EN.Certificate.ReplayGluingRows.Bloc\
    k058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove327 v21398/EN.Certificate.ReplayGluingR\
    ows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove351 v21415/EN.Certificate.Repla\
    yGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove405 v33330/EN.Certifica\
    te.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v33368/EN.C\
    ertificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove483 v33\
    575/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMov\
    e509 v33653/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004\
    .maskMove531 v33575/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0004.maskMove557 v33653/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0004.maskMove577 v34416/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0004.maskMove600 v34454/EN.Certificate.ReplayGluingRows.Block058.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0005.maskMove648;v21097/EN.Certificate.ReplayGluingRows.Block058.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove180 v21125/EN.Certificate.ReplayGluingRows.Bl\
    ock058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove214 v21186/EN.Certificate.ReplayGluin\
    gRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v21224/EN.Certificate.Rep\
    layGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove273 v21175/EN.Certifi\
    cate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove305 v21214/EN\
    .Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove327 v\
    21396/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskM\
    ove348 v21413/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    03.maskMove402 v33325/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0003.maskMove454 v33363/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0003.maskMove484 v33571/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0003.maskMove509 v33649/EN.Certificate.ReplayGluingRows.Block058.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0004.maskMove531 v33552/EN.Certificate.ReplayGluingRows.Block058\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove557 v33630/EN.Certificate.ReplayGluingRows.\
    Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove577 v34412/EN.Certificate.ReplayGlu\
    ingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove602 v34450/EN.Certificate.R\
    eplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove650;v21098/EN.Certi\
    ficate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove178 v21120/\
    EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove21\
    4 v21184/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove244 v21221/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove274 v21177/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove306 v21209/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove327 v21393/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove352 v21410/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove406 v33311/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove454 v33349/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove484 v33560/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove509 v33638/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove531 v33535/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove557 v336\
    13/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    577 v34400/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove603 v34438/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0005.maskMove651;v28464/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove183 v28574/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove215 v28695/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove245 v28827/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v33331/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove307 v33369/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove328 v33579/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove353 v33657/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove407 v34958/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove455 v3\
    5289/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve485 v35000/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove510 v35340/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove532 v39187/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove558 v39265/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove578 v39343/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove604 v39434/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove652;v28471/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove183 v28581/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove215 v28702/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove245 v28834/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v33334/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove308 \
    v33372/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move329 v33582/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove353 v33660/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove407 v34946/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove455 v35286/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove485 v34988/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove510 v35337/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove532 v39184/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove558 v39262/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove578 v39340/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove604 v39431/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove652;v28459\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove18\
    3 v28569/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove215 v28690/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove245 v28822/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove275 v33331/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove308 v33369/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove329 v33576/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove353 v33654/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove407 v34932/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove456 v35277/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove486 v34974/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove511 v35328/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove533 v391\
    77/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    558 v39255/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove578 v39333/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove604 v39424/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0005.maskMove652;v28470/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove183 v28580/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove215 v28701/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove245 v28833/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v33327/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove307 v33365/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove328 v33572/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove353 v33650/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove407 v3\
    4959/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve456 v35290/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove486 v35001/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove511 v35341/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove533 v39172/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove558 v39250/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove578 v39328/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove604 v39419/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove652;v28469/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove183 v28579/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove215 v28700/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove245 v28832/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 \
    v33313/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move307 v33351/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove328 v33561/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove353 v33639/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove407 v34938/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove456 v35281/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove486 v34980/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove511 v35332/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove533 v39159/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove558 v39237/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove578 v39315/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove604 v39406\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove65\
    2;v20149/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove188 v20429/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove220 v20496/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove248 v20592/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove278 v21107/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove312 v21156/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove332 v21294/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove363 v21349/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove416 v29123/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove461 v29255/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove491 v29399/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove514 v295\
    55/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    536 v31755/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove562 v31839/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove581 v31920/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove614 v31985/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0005.maskMove661;v20137/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove189 v20416/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove222 v20488/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove249 v20584/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove279 v21101/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove312 v21136/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove332 v21290/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove363 v2\
    1336/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve416 v29111/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove461 v29243/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove491 v29387/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove514 v29543/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove536 v31749/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove562 v31815/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove581 v31915/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove614 v31969/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove661"

/-- Consecutive entries of Row011From000Witnesses, part 1. -/
noncomputable def Row011From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v20143/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove189 v20423/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove222 v20492/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove249 \
    v20588/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move279 v21108/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove312 v21157/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove332 v21293/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove363 v21348/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove416 v29117/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove461 v29249/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove491 v29393/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove514 v29549/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove536 v31754/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove562 v31838/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove581 v31919\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove61\
    4 v31984/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.ma\
    skMove661;v20153/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove189 v20432/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove222 v20498/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove249 v20594/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove279 v21110/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove312 v21149/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove332 v21297/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove363 v21345/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove416 v29125/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove461 v29257/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove491 v294\
    01/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    514 v29557/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove536 v31758/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove562 v31833/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove581 v31923/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove614 v31980/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0005.maskMove661;v20154/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove189 v20433/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove222 v20497/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove249 v20593/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove279 v21111/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove312 v21152/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove333 v2\
    1296/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve363 v21342/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove417 v29124/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove461 v29256/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove491 v29400/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove514 v29556/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove536 v31757/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove562 v31828/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove581 v31922/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove614 v31976/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove662;v32144/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove194 v32245/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove228 \
    v32355/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move252 v32451/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove282 v33104/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove316 v35042/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove336 v35471/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove370 v35495/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove423 v33324/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove465 v39147/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove495 v39147/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove518 v40953/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove543 v33551/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove565 v39303\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove58\
    4 v40386/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove621 v41544/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0005.maskMove669;v32132/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove194 v32253/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove228 v32361/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove252 v32457/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove282 v33090/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove316 v35030/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove336 v35468/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove371 v35492/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove424 v33310/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove465 v391\
    45/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    495 v39138/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove518 v40946/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove543 v33549/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove565 v39301/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove584 v40385/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove622 v41528/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0005.maskMove670;v32149/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove194 v32251/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove228 v32360/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v32456/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove282 v33105/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove317 v3\
    5016/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve337 v35461/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove374 v35485/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove427 v33325/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove466 v39148/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove495 v39173/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove518 v40950/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove543 v33552/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove565 v39304/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove584 v40389/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove622 v41534/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove670;v32150/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove194 \
    v32254/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move228 v32362/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove252 v32458/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove282 v33106/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove317 v35043/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove337 v35472/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove373 v35496/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove426 v33326/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove466 v39152/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove495 v39169/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove518 v40951/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove542 v33553\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove56\
    5 v39308/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove584 v40387/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove621 v41541/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0005.maskMove669;v32150/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove195 v32252/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove228 v32360/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v32456/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove283 v33108/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove317 v35022/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v35461/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove375 v35485/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove428 v333\
    28/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    466 v39150/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove495 v39171/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove518 v40941/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove543 v33555/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove565 v39306/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove584 v40388/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove622 v41510/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove670;v23656/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove200 v23718/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove231 v23796/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove260 v23864/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove290 v3\
    2622/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve320 v32754/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove340 v32885/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove380 v33001/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove433 v33316/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove472 v33564/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove499 v33420/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove522 v33720/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove547 v39162/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove568 v39318/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove589 v39487/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove625 v39669/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove674;\
    v23649/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move202 v23713/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove232 v23792/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove262 v23860/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove292 v32615/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove320 v32747/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v32879/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove380 v32995/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove433 v33306/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove472 v33557/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove499 v33413/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove522 v33713\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove54\
    7 v39154/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove568 v39310/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove589 v39479/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove625 v39661/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0005.maskMove674"

/-- Consecutive entries of Row011From000Witnesses, part 2. -/
noncomputable def Row011From000WitnessesChunk2 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v23659/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove202 v23719/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove232 v23797/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v23865/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove292 v32623/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove320 v32755/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v32886/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove380 v330\
    02/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    433 v33322/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove472 v33568/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove499 v33424/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove522 v33724/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove547 v39165/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove568 v39321/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove589 v39490/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove625 v39672/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove674;v23660/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove202 v23721/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove232 v23798/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v2\
    3866/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve292 v32626/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove320 v32758/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove340 v32888/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove380 v33004/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove433 v33319/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove472 v33566/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove499 v33422/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove522 v33722/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove547 v39167/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove568 v39323/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove589 v39492/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove625 \
    v39674/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.mask\
    Move674;v23661/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove202 v23720/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove232 v23797/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove263 v23865/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove293 v32624/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove320 v32756/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v32886/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove381 v33002/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove434 v33320/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove472 v33565/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove499 v33421\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove52\
    2 v33721/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove547 v39163/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove568 v39319/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove589 v39488/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove625 v39670/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0005.maskMove674"

/-- The serialization and relabeling witnesses for row 011 from column 000. -/
noncomputable def Row011From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  Row011From000WitnessesChunk0 ++ Row011From000WitnessesChunk1 ++ Row011From000WitnessesChunk2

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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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

end EN.Certificate.ReplayGluingRows.Block058.Rows008From000
end
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block058 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block058



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block058.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block058.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The serialized patterns and relabeling witnesses for the flag-pair cells. -/
def gluingRows : Array (Array (List PatternKey × List (ℕ × ReplayPermutation))) := #[
  EN.Certificate.ReplayGluingRows.Block058.Rows000From000.Row000From000,
  EN.Certificate.ReplayGluingRows.Block058.Rows000From000.Row001From000,
  EN.Certificate.ReplayGluingRows.Block058.Rows000From000.Row002From000,
  EN.Certificate.ReplayGluingRows.Block058.Rows000From000.Row003From000,
  EN.Certificate.ReplayGluingRows.Block058.Rows000From000.Row004From000,
  EN.Certificate.ReplayGluingRows.Block058.Rows000From000.Row005From000,
  EN.Certificate.ReplayGluingRows.Block058.Rows000From000.Row006From000,
  EN.Certificate.ReplayGluingRows.Block058.Rows000From000.Row007From000,
  EN.Certificate.ReplayGluingRows.Block058.Rows008From000.Row008From000,
  EN.Certificate.ReplayGluingRows.Block058.Rows008From000.Row009From000,
  EN.Certificate.ReplayGluingRows.Block058.Rows008From000.Row010From000,
  EN.Certificate.ReplayGluingRows.Block058.Rows008From000.Row011From000,
  EN.Certificate.ReplayGluingRows.Block058.Rows008From000.Row012From000,
  EN.Certificate.ReplayGluingRows.Block058.Rows008From000.Row013From000,
  EN.Certificate.ReplayGluingRows.Block058.Rows008From000.Row014From000,
  EN.Certificate.ReplayGluingRows.Block058.Rows008From000.Row015From000,
  EN.Certificate.ReplayGluingRows.Block058.Rows016From000.Row016From000,
  EN.Certificate.ReplayGluingRows.Block058.Rows016From000.Row017From000,
  EN.Certificate.ReplayGluingRows.Block058.Rows016From000.Row018From000,
  EN.Certificate.ReplayGluingRows.Block058.Rows016From000.Row019From000,
  EN.Certificate.ReplayGluingRows.Block058.Rows016From000.Row020From000,
  EN.Certificate.ReplayGluingRows.Block058.Rows016From000.Row021From000,
  EN.Certificate.ReplayGluingRows.Block058.Rows016From000.Row022From000,
  EN.Certificate.ReplayGluingRows.Block058.Rows016From000.Row023From000,
  EN.Certificate.ReplayGluingRows.Block058.Rows024From000.Row024From000,
  EN.Certificate.ReplayGluingRows.Block058.Rows024From000.Row025From000,
  EN.Certificate.ReplayGluingRows.Block058.Rows024From000.Row026From000,
  EN.Certificate.ReplayGluingRows.Block058.Rows024From000.Row027From000,
  EN.Certificate.ReplayGluingRows.Block058.Rows024From000.Row028From000,
  EN.Certificate.ReplayGluingRows.Block058.Rows024From000.Row029From000,
  EN.Certificate.ReplayGluingRows.Block058.Rows024From000.Row030From000,
  EN.Certificate.ReplayGluingRows.Block058.Rows024From000.Row031From000,
  EN.Certificate.ReplayGluingRows.Block058.Rows032From000.Row032From000,
  EN.Certificate.ReplayGluingRows.Block058.Rows032From000.Row033From000
]

/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
  (((gluingRows[i.val]?.getD #[])[j.val]?.getD ([], [])).1)

theorem cellsOK (i j : Fin block.flags.size) (hupper : i ≤ j) :
    ∃ F G, decodeFlag root block.flags[i.val] = some F ∧
      decodeFlag root block.flags[j.val] = some G ∧
      RootedFlag.replayGluing F G = some (keys i j) := by
  fin_cases i
  · exact EN.Certificate.ReplayGluingRows.Block058.Rows000From000.Row000From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block058.Rows000From000.Row001From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block058.Rows000From000.Row002From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block058.Rows000From000.Row003From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block058.Rows000From000.Row004From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block058.Rows000From000.Row005From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block058.Rows000From000.Row006From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block058.Rows000From000.Row007From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block058.Rows008From000.Row008From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block058.Rows008From000.Row009From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block058.Rows008From000.Row010From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block058.Rows008From000.Row011From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block058.Rows008From000.Row012From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block058.Rows008From000.Row013From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block058.Rows008From000.Row014From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block058.Rows008From000.Row015From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block058.Rows016From000.Row016From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block058.Rows016From000.Row017From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block058.Rows016From000.Row018From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block058.Rows016From000.Row019From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block058.Rows016From000.Row020From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block058.Rows016From000.Row021From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block058.Rows016From000.Row022From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block058.Rows016From000.Row023From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block058.Rows024From000.Row024From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block058.Rows024From000.Row025From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block058.Rows024From000.Row026From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block058.Rows024From000.Row027From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block058.Rows024From000.Row028From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block058.Rows024From000.Row029From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block058.Rows024From000.Row030From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block058.Rows024From000.Row031From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block058.Rows032From000.Row032From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block058.Rows032From000.Row033From000OK j hupper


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
    EN.Certificate.ReplaySquareRows.Block058.matrixQ (reflectUpperKeys keys)

theorem table_nonneg {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate table (fun K => tK K H w D) :=
  replayBlock_nonneg_upper H w D block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block058.matrixQ_eq
    (fun i j hij _ => keys_eq i j hij) weightsOK hD hmax hw

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := replayBlockTerms EN.Certificate.ReplaySquareRows.Block058.matrixQ
    (reflectUpperKeys keys)

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ block.flags.size) : ReplayTerms :=
  replayBlockTermsSlice EN.Certificate.ReplaySquareRows.Block058.matrixQ (reflectUpperKeys keys)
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


end EN.Certificate.ReplayVerifiedBlock.Block058
end
end
