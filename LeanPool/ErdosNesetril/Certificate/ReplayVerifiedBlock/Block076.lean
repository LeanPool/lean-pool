/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.RowLiteral
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block059.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Targets
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingTemplateBridge
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P026
public import LeanPool.ErdosNesetril.Replay.Keys.P027
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block073Matrix
public import LeanPool.ErdosNesetril.Replay.Batches.GluingBlock076.B0001
public import LeanPool.ErdosNesetril.Replay.Batches.GluingBlock076.B0002

/-! Check gluing witnesses and assemble the verified table for block 076. -/

@[expose] public section

/- ENReplay.Batches.GluingBlock076.B0000 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block076.Rows000From000

open EN.Certificate.ReplayGluingRows.Block076
    EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 000 starting at column 000. -/
noncomputable def Row000From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    "v01372 v02149;v01309 v02065;v01388 v02181;v02513 v02772;v02539 v02751;v02526 v02696;v02717 v03\
    055;v02586 v02882;v02675 v02979;v02738 v03000;v09492 v09792 v09600 v10044;v09501 v09796 v0958\
    6 v10023;v09496 v09785 v09607 v10037;v09504 v09774 v09560 v10002;v09574 v10009 v12566 v12735;v\
    09520 v09834 v12528 v12621;v09586 v10023 v12578 v12742;v09581 v09960 v12573 v12717;v09553 v099\
    25 v12559 v12689;v09758 v10956 v10030 v11065;v09747 v10939 v09890 v11033;v09770 v10967 v09967 \
    v11058;v09785 v10962 v10037 v11071;v09781 v10949 v09932 v11040;v09600 v10044 v12818 v13127;v09\
    527 v09848 v12773 v13082;v09586 v10023 v12822 v13131;v09567 v09939 v12806 v13115;v09593 v0997\
    4 v12773 v13082;v10307 v11230 v13566 v14006;v10281 v11209 v13472 v13978;v10319 v11102 v13538 v\
    13914;v10326 v11236 v13578 v14018;v10347 v11183 v13573 v13946"

/-- The serialization and relabeling witnesses for row 000 from column 000. -/
noncomputable def Row000From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    "v01372/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move0 v02149/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove19;v01309/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove1 v02065/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove20;v01388/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove1 v02181/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove20;v02513/EN.Certificate.ReplayGluingRows.Block076.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove6 v02772/EN.Certificate.ReplayGluingRows.Block076.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove22;v02539/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove4 v02751/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove21;v02526/EN.Certificate.ReplayG\
    luingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove6 v02696/EN.Certificate.R\
    eplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove21;v02717/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove9 v03055/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove23;v02\
    586/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
    e9 v02882/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove23;v02675/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove10 v02979/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove23;v02738/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove9 v03000/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove24;v09492/EN.Certificate.ReplayGluingRows.Block076.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove33 v09792/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove82 v09600/EN.Certificate.ReplayGluingRows.Bloc\
    k076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v10044/EN.Certificate.ReplayGluingR\
    ows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove150;v09501/EN.Certificate.Repla\
    yGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove33 v09796/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove83 v09586/EN.Cer\
    tificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v1002\
    3/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove1\
    50;v09496/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove39 v09785/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove83 v09607/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove117 v10037/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove150;v09504/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove36 v09774/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove82 v09560/EN.Certificate.ReplayGluingRows.Block076\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v10002/EN.Certificate.ReplayGluingRows.\
    Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove150;v09574/EN.Certificate.ReplayGlu\
    ingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove40 v10009/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove86 v12566/EN.Certifi\
    cate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove118 v12735/EN\
    .Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove151;v\
    09520/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove40 v09834/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove86 v12528/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove118 v12621/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove151;v09586/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove40 v10023/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove86 v12578/EN.Certificate.ReplayGluingRows.Block076.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove118 v12742/EN.Certificate.ReplayGluingRows.Bloc\
    k076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove151;v09581/EN.Certificate.ReplayGluingR\
    ows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove40 v09960/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove86 v12573/EN.Certificate\
    .ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove119 v12717/EN.Cer\
    tificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove151;v0955\
    3/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove4\
    1 v09925/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove86 v12559/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove119 v12689/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0001.maskMove151;v09758/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove42 v10956/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove87 v10030/EN.Certificate.ReplayGluingRows.Block076.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove122 v11065/EN.Certificate.ReplayGluingRows.Block076\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove153;v09747/EN.Certificate.ReplayGluingRows.\
    Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove42 v10939/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove88 v09890/EN.Certificate.Rep\
    layGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove122 v11033/EN.Certifi\
    cate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove154;v09770/EN\
    .Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove44 v1\
    0967/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve88 v09967/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove122 v11058/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove154;v09785/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove42 v10962/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove87 v10037/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove122 v11071/EN.Certificate.ReplayGluingRows.Block076.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove153;v09781/EN.Certificate.ReplayGluingRows.Bloc\
    k076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove45 v10949/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove90 v09932/EN.Certificate.ReplayG\
    luingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove122 v11040/EN.Certificate\
    .ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove156;v09600/EN.Cer\
    tificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove46 v10044\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove9\
    4 v12818/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove125 v13127/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove159;v09527/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove46 v09848/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove94 v12773/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove123 v13082/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove157;v09586/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove46 v10023/EN.Certificate.ReplayGluingRows.\
    Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove94 v12822/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove125 v13131/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove159;v09567/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove47 v09939/EN\
    .Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove94 v1\
    2806/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve123 v13115/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove157;v09593/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove47 v09974/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove94 v12773/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove124 v13082/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove158;v10307/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove48 v11230/EN.Certificate.ReplayGluingRows.Bloc\
    k076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove95 v13566/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove126 v14006/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove160;v10281/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove48 v11209/EN.Cer\
    tificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove96 v13472\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove12\
    6 v13978/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove161;v10319/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove48 v11102/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove95 v13538/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove127 v13914/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove160;v10326/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove48 v11236/EN.Certificate.ReplayGluingRows.Block076\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove96 v13578/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove126 v14018/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove161;v10347/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove48 v11183/EN.Certifi\
    cate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove95 v13573/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove126 v1\
    3946/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve160"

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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template0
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template0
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template0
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
    ";v01293 v02049;v01351 v02128;v02526 v02696;v02539 v02675;v02539 v02662;v02641 v03034;v025\
      65 v02861;v02662 v02958;v02675 v02958;v09496 v09785 v09567 v09939;v09504 v09774 v09553 v\
      09925;v09504 v09781 v09560 v09932;v09501 v09770 v09548 v09918;v09541 v09988 v12549 v1270\
      3;v09513 v09827 v12521 v12614;v09560 v10002 v12559 v12689;v09553 v09953 v12559 v12696;v0\
      9548 v09918 v12556 v12685;v09765 v10939 v09995 v11033;v09747 v10933 v09876 v11015;v0978\
      1 v10949 v09953 v11026;v09774 v10949 v10002 v11040;v09770 v10946 v09918 v11021;v09607 v1\
      0037 v12806 v13115;v09527 v09841 v12766 v13075;v09593 v10016 v12812 v13121;v09560 v0993\
      2 v12802 v13111;v09586 v09967 v12766 v13075;v10314 v11209 v13526 v13978;v10281 v11203 v1\
      3465 v13972;v10319 v11095 v13533 v13907;v10340 v11223 v13545 v13999;v10333 v11176 v1353\
      8 v13939"

/-- The serialization and relabeling witnesses for row 001 from column 000. -/
noncomputable def Row001From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";v01293/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mas\
    kMove0 v02049/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove19;v01351/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove0 v02128/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove19;v02526/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove2 v02696/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove22;v02539/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove3 v02675/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove22;v02539/EN.Certificate.ReplayGluingRows.Bl\
    ock076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove7 v02662/EN.Certificate.ReplayGluingR\
    ows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove22;v02641/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove9 v03034/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove23;v02565/EN.Certi\
    ficate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove9 v02861/EN\
    .Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove23;v0\
    2662/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve9 v02958/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove23;v02675/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove9 v02958/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove24;v09496/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove34 v09785/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0000.maskMove84 v09567/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0000.maskMove117 v09939/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove150;v09504/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove35 v09774/EN.Certificate.ReplayGluin\
    gRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v09553/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove117 v09925/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove150;v09504/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove34 v09\
    781/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
    e83 v09560/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove117 v09932/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove150;v09501/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove36 v09770/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove82 v09548/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove117 v09918/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove150;v09541/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove40 v09988/EN.Certificate.ReplayGluingRow\
    s.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove86 v12549/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove118 v12703/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove152;v09513/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove40 v09827/\
    EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove86 \
    v12521/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move118 v12614/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove151;v09560/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove40 v10002/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove86 v12559/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove121 v12689/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove152;v09553/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove40 v09953/EN.Certificate.ReplayGluingRows.Bl\
    ock076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove86 v12559/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove118 v12696/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove152;v09548/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove40 v09918/EN.C\
    ertificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove86 v125\
    56/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    119 v12685/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove151;v09765/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove43 v10939/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove87 v09995/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove122 v11033/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove153;v09747/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove43 v10933/EN.Certificate.ReplayGluingRows.Block0\
    76.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove87 v09876/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove122 v11015/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove153;v09781/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove44 v10949/EN.Certi\
    ficate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove91 v09953/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove122 \
    v11026/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move153;v09774/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    000.maskMove43 v10949/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0000.maskMove87 v10002/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove122 v11040/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove153;v09770/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0000.maskMove45 v10946/EN.Certificate.ReplayGluingRows.Block076.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove87 v09918/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove122 v11021/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove153;v09607/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove46 v10037/EN.Certifica\
    te.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove94 v12806/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove125 v131\
    15/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    159;v09527/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove47 v09841/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove94 v12766/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove123 v13075/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove157;v09593/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove46 v10016/EN.Certificate.ReplayGluingRows.Block076.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove94 v12812/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove125 v13121/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove159;v09560/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove47 v09932/EN.Certificate.R\
    eplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove94 v12802/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove125 v13111/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove159;\
    v09586/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move47 v09967/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove94 v12766/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove124 v13075/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove158;v10314/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove48 v11209/EN.Certificate.ReplayGluingRows.Block076.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove95 v13526/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove126 v13978/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove160;v10281/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove49 v11203/EN.Certificate.Repla\
    yGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove95 v13465/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove126 v13972/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove160;v103\
    19/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    49 v11095/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove95 v13533/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove126 v13907/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove160;v10340/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove49 v11223/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove95 v13545/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove126 v13999/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove160;v10333/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove49 v11176/EN.Certificate.ReplayGlu\
    ingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove95 v13538/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove126 v13939/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove160"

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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template0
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template0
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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

end EN.Certificate.ReplayGluingRows.Block076.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block076.Rows000From000

open EN.Certificate.ReplayGluingRows.Block076
    EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 002 starting at column 000. -/
noncomputable def Row002From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;v01430 v02260;v02539 v02751;v02526 v02738;v02539 v02675;v02751 v03076;v02607 v02903;v02696 v\
    03000;v02751 v02979;v09504 v09774 v09593 v09974;v09496 v09785 v09581 v09960;v09501 v09770 v095\
    86 v09967;v09504 v09781 v09553 v09953;v09593 v10016 v12582 v12728;v09527 v09841 v12538 v12632;\
    v09607 v10037 v12573 v12717;v09586 v09967 v12578 v12724;v09560 v09932 v12559 v12696;v09774 v10\
    967 v10016 v11058;v09754 v10949 v09883 v11026;v09785 v10962 v09960 v11053;v09796 v10967 v1002\
    3 v11058;v09774 v10949 v09925 v11026;v09560 v10002 v12773 v13082;v09513 v09827 v12780 v13089;v\
    09541 v09988 v12789 v13098;v09548 v09918 v12766 v13075;v09553 v09953 v12785 v13094;v10333 v112\
    36 v13592 v14018;v10300 v11223 v13512 v13999;v10366 v11108 v13559 v13926;v10380 v11250 v13611 \
    v14045;v10406 v11189 v13592 v13958"

/-- The serialization and relabeling witnesses for row 002 from column 000. -/
noncomputable def Row002From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;v01430/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove0 v02260/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    000.maskMove19;v02539/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0000.maskMove5 v02751/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove22;v02526/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove5 v02738/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove22;v02539/EN.Certificate.ReplayGluingRows.Block076.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove8 v02675/EN.Certificate.ReplayGluingRows.Block076\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove21;v02751/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove9 v03076/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove23;v02607/EN.Certificate.Repla\
    yGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove9 v02903/EN.Certificate\
    .ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove23;v02696/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove10 v03000/\
    EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove23;\
    v02751/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move10 v02979/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove24;v09504/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove33 v09774/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove85 v09593/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove117 v09974/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove150;v09496/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove37 v09785/EN.Certificate.ReplayGluingRows.Bloc\
    k076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove85 v09581/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove117 v09960/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove150;v09501/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove38 v09770/EN.Cer\
    tificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove83 v09586\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove11\
    7 v09967/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove150;v09504/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove37 v09781/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove82 v09553/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove116 v09953/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove150;v09593/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove40 v10016/EN.Certificate.ReplayGluingRows.Block076\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove86 v12582/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove118 v12728/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove152;v09527/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove41 v09841/EN.Certifi\
    cate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove86 v12538/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove119 v1\
    2632/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve151;v09607/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove40 v10037/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove86 v12573/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove121 v12717/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove152;v09586/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove41 v09967/EN.Certificate.ReplayGluingRows.Block076.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove86 v12578/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove119 v12724/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove151;v09560/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove41 v09932/EN.Certificate\
    .ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove86 v12559/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove120 v12696\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove15\
    1;v09774/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove42 v10967/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove87 v10016/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove122 v11058/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove153;v09754/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove45 v10949/EN.Certificate.ReplayGluingRows.Block076.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove92 v09883/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove122 v11026/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove154;v09785/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove44 v10962/EN.Certificate.Rep\
    layGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove91 v09960/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove122 v11053/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove153;v0\
    9796/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve45 v10967/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove89 v10023/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove122 v11058/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove155;v09774/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove45 v10949/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove93 v09925/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove122 v11026/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove156;v09560/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove46 v10002/EN.Certificate.ReplayG\
    luingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove94 v12773/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove125 v13082/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove159;v09513\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove4\
    6 v09827/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove94 v12780/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove125 v13089/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0001.maskMove159;v09541/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove46 v09988/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove94 v12789/EN.Certificate.ReplayGluingRows.Block076.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove125 v13098/EN.Certificate.ReplayGluingRows.Block076\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove159;v09548/EN.Certificate.ReplayGluingRows.\
    Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove46 v09918/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove94 v12766/EN.Certificate.Rep\
    layGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove125 v13075/EN.Certifi\
    cate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove159;v09553/EN\
    .Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove46 v0\
    9953/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve94 v12785/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove125 v13094/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove159;v10333/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove48 v11236/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove95 v13592/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove126 v14018/EN.Certificate.ReplayGluingRows.Block076.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove160;v10300/EN.Certificate.ReplayGluingRows.Bloc\
    k076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove48 v11223/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove96 v13512/EN.Certificate.ReplayG\
    luingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove126 v13999/EN.Certificate\
    .ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove161;v10366/EN.Cer\
    tificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove48 v11108\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove9\
    5 v13559/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove127 v13926/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove160;v10380/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove48 v11250/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove95 v13611/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove126 v14045/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove160;v10406/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove48 v11189/EN.Certificate.ReplayGluingRows.\
    Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove95 v13592/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove127 v13958/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove160"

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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template0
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
    ";;;v01372 v02149;v01388 v02181;v01309 v02065;v02717 v03055;v02738 v03000;v02675 v02979;v02586 \
    v02882;v05449 v08274 v06298 v08761;v05454 v08291 v06312 v08796;v05421 v08239 v06263 v08719;v05\
    459 v08284 v06319 v08789;v09574 v10009 v12566 v12735;v09581 v09960 v12573 v12717;v09586 v1002\
    3 v12578 v12742;v09520 v09834 v12528 v12621;v09553 v09925 v12559 v12689;v07594 v10399 v07841 v\
    10719;v07607 v10347 v07801 v10572;v07581 v10333 v07768 v10614;v07601 v10380 v07848 v10712;v076\
    12 v10300 v07808 v10523;v06298 v08761 v09125 v12062;v06305 v08768 v09135 v12072;v06312 v08796 \
    v09130 v12079;v06221 v08670 v09099 v12030;v06326 v08782 v09135 v12072;v10307 v13566 v11230 v14\
    006;v10347 v13573 v11183 v13946;v10326 v13578 v11236 v14018;v10319 v13538 v11102 v13914;v1028\
    1 v13472 v11209 v13978"

/-- The serialization and relabeling witnesses for row 003 from column 000. -/
noncomputable def Row003From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;v01372/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      000.maskMove11 v02149/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Ma\
      skMoves.Part0000.maskMove25;v01388/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0000.maskMove12 v02181/EN.Certificate.ReplayGluingRows.Block076\
      .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove26;v01309/EN.Certificate.ReplayGluing\
      Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove12 v02065/EN.Certificate\
      .ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove26;v02717/E\
      N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
      ve13 v03055/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Pa\
      rt0000.maskMove28;v02738/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0000.maskMove13 v03000/EN.Certificate.ReplayGluingRows.Block076.SharedRow\
      sb657caa4c1b7.MaskMoves.Part0000.maskMove27;v02675/EN.Certificate.ReplayGluingRows.Block\
      076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove14 v02979/EN.Certificate.ReplayGlu\
      ingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove28;v02586/EN.Certific\
      ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove13 v0288\
      2/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mas\
      kMove28;v05449/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0000.maskMove50 v08274/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c\
      1b7.MaskMoves.Part0000.maskMove98 v06298/EN.Certificate.ReplayGluingRows.Block076.Shared\
      Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove128 v08761/EN.Certificate.ReplayGluingRows.B\
      lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove162;v05454/EN.Certificate.Repl\
      ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove50 v08291/EN.Cer\
      tificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove98 \
      v06312/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      1.maskMove128 v08796/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
      kMoves.Part0001.maskMove162;v05421/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0000.maskMove50 v08239/EN.Certificate.ReplayGluingRows.Block076\
      .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove97 v06263/EN.Certificate.ReplayGluing\
      Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove128 v08719/EN.Certificat\
      e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove162;v05459\
      /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
      Move51 v08284/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.\
      Part0000.maskMove97 v06319/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
      b7.MaskMoves.Part0001.maskMove128 v08789/EN.Certificate.ReplayGluingRows.Block076.Shared\
      Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove162;v09574/EN.Certificate.ReplayGluingRows.B\
      lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove54 v10009/EN.Certificate.Repla\
      yGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove100 v12566/EN.Cer\
      tificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove13\
      3 v12735/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      001.maskMove166;v09581/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
      askMoves.Part0000.maskMove54 v09960/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb\
      657caa4c1b7.MaskMoves.Part0000.maskMove100 v12573/EN.Certificate.ReplayGluingRows.Block0\
      76.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove134 v12717/EN.Certificate.ReplayGlu\
      ingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove166;v09586/EN.Certifi\
      cate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove54 v100\
      23/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
      skMove100 v12578/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
      es.Part0001.maskMove133 v12742/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0001.maskMove166;v09520/EN.Certificate.ReplayGluingRows.Block076.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove54 v09834/EN.Certificate.ReplayGluingRow\
      s.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove100 v12528/EN.Certificate.R\
      eplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove133 v12621/EN\
      .Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMov\
      e166;v09553/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Pa\
      rt0000.maskMove55 v09925/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0000.maskMove100 v12559/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0001.maskMove134 v12689/EN.Certificate.ReplayGluingRows.Blo\
      ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove166;v07594/EN.Certificate.Replay\
      GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove60 v10399/EN.Certi\
      ficate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove106 v\
      07841/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001\
      .maskMove137 v10719/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mask\
      Moves.Part0001.maskMove169;v07607/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb65\
      7caa4c1b7.MaskMoves.Part0000.maskMove60 v10347/EN.Certificate.ReplayGluingRows.Block076.\
      SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove105 v07801/EN.Certificate.ReplayGluing\
      Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove137 v10572/EN.Certificat\
      e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove169;v07581\
      /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
      Move61 v10333/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.\
      Part0000.maskMove106 v07768/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c\
      1b7.MaskMoves.Part0001.maskMove137 v10614/EN.Certificate.ReplayGluingRows.Block076.Share\
      dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove169;v07601/EN.Certificate.ReplayGluingRows.\
      Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove60 v10380/EN.Certificate.Repl\
      ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove106 v07848/EN.Ce\
      rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove13\
      7 v10712/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      001.maskMove169;v07612/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
      askMoves.Part0000.maskMove60 v10300/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb\
      657caa4c1b7.MaskMoves.Part0000.maskMove106 v07808/EN.Certificate.ReplayGluingRows.Block0\
      76.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove138 v10523/EN.Certificate.ReplayGlu\
      ingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove169;v06298/EN.Certifi\
      cate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove66 v087\
      61/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
      skMove109 v09125/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
      es.Part0001.maskMove140 v12062/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0001.maskMove172;v06305/EN.Certificate.ReplayGluingRows.Block076.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove66 v08768/EN.Certificate.ReplayGluingRow\
      s.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v09135/EN.Certificate.R\
      eplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove141 v12072/EN\
      .Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMov\
      e173;v06312/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Pa\
      rt0000.maskMove66 v08796/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0000.maskMove109 v09130/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0001.maskMove140 v12079/EN.Certificate.ReplayGluingRows.Blo\
      ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove172;v06221/EN.Certificate.Replay\
      GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove66 v08670/EN.Certi\
      ficate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v\
      09099/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001\
      .maskMove141 v12030/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mask\
      Moves.Part0001.maskMove173;v06326/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb65\
      7caa4c1b7.MaskMoves.Part0000.maskMove66 v08782/EN.Certificate.ReplayGluingRows.Block076.\
      SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v09135/EN.Certificate.ReplayGluing\
      Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove143 v12072/EN.Certificat\
      e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove175;v10307\
      /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
      Move71 v13566/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.\
      Part0000.maskMove112 v11230/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c\
      1b7.MaskMoves.Part0001.maskMove146 v14006/EN.Certificate.ReplayGluingRows.Block076.Share\
      dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove178;v10347/EN.Certificate.ReplayGluingRows.\
      Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove71 v13573/EN.Certificate.Repl\
      ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove112 v11183/EN.Ce\
      rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove14\
      6 v13946/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      001.maskMove178;v10326/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
      askMoves.Part0000.maskMove71 v13578/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb\
      657caa4c1b7.MaskMoves.Part0000.maskMove112 v11236/EN.Certificate.ReplayGluingRows.Block0\
      76.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove147 v14018/EN.Certificate.ReplayGlu\
      ingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove179;v10319/EN.Certifi\
      cate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove71 v135\
      38/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
      skMove113 v11102/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
      es.Part0001.maskMove146 v13914/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0001.maskMove178;v10281/EN.Certificate.ReplayGluingRows.Block076.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove71 v13472/EN.Certificate.ReplayGluingRow\
      s.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove112 v11209/EN.Certificate.R\
      eplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove147 v13978/EN\
      .Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMov\
      e179"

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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template9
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template9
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template9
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template9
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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

end EN.Certificate.ReplayGluingRows.Block076.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block076.Rows000From000

open EN.Certificate.ReplayGluingRows.Block076
    EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 004 starting at column 000. -/
noncomputable def Row004From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;v01430 v02260;v01351 v02128;v02751 v03076;v02751 v02979;v02696 v03000;v02607 v02903;v\
      05459 v08284 v06326 v08782;v05471 v08325 v06375 v08880;v05435 v08260 v06291 v08740;v0548\
      5 v08320 v06389 v08873;v09593 v10016 v12582 v12728;v09586 v09967 v12578 v12724;v09607 v1\
      0037 v12573 v12717;v09527 v09841 v12538 v12632;v09560 v09932 v12559 v12696;v07616 v1040\
      6 v07854 v10698;v07616 v10333 v07815 v10558;v07588 v10347 v07775 v10600;v07616 v10392 v0\
      7854 v10691;v07616 v10300 v07815 v10509;v06319 v08789 v09135 v12072;v06347 v08824 v0916\
      1 v12114;v06368 v08894 v09147 v12125;v06242 v08698 v09118 v12049;v06389 v08873 v09173 v1\
      2120;v10333 v13592 v11236 v14018;v10406 v13592 v11189 v13958;v10380 v13611 v11250 v14045\
      \x3bv10366 v13559 v11108 v13926;v10300 v13512 v11223 v13999"

/-- The serialization and relabeling witnesses for row 004 from column 000. -/
noncomputable def Row004From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;v01430/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove11 v02260/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove25;v01351/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove12 v02128/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove26;v02751/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove13 v03076/EN.Certificate.ReplayGluingRows.Block076.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove28;v02751/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove14 v02979/EN.Certificate.ReplayGluingRows.Bl\
    ock076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove27;v02696/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove14 v03000/EN.Certificate.Repla\
    yGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove28;v02607/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove13 v02903/EN.Cer\
    tificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove28;v05459\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove5\
    0 v08284/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove98 v06326/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0001.maskMove128 v08782/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0001.maskMove162;v05471/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove50 v08325/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove98 v06375/EN.Certificate.ReplayGluingRows.Block076.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove128 v08880/EN.Certificate.ReplayGluingRows.Block076\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove162;v05435/EN.Certificate.ReplayGluingRows.\
    Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove50 v08260/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove97 v06291/EN.Certificate.Rep\
    layGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove128 v08740/EN.Certifi\
    cate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove162;v05485/EN\
    .Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove50 v0\
    8320/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve98 v06389/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001\
    .maskMove128 v08873/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove162;v09593/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove54 v10016/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove100 v12582/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove133 v12728/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove165;v09586/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove55 v09967/EN.Certificate.ReplayGluingR\
    ows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove100 v12578/EN.Certificate.Repla\
    yGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove134 v12724/EN.Certifica\
    te.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove166;v09607/EN.C\
    ertificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove54 v100\
    37/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    100 v12573/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove132 v12717/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove165;v09527/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove55 v09841/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove100 v12538/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0001.maskMove134 v12632/EN.Certificate.ReplayGluingRows.Block076.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove166;v09560/EN.Certificate.ReplayGluingRows.Bloc\
    k076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove55 v09932/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove100 v12559/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove131 v12696/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove166;v07616/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove60 v1040\
    6/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove1\
    06 v07854/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove137 v10698/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0001.maskMove169;v07616/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove61 v10333/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove105 v07815/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove137 v10558/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove169;v07588/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove61 v10347/EN.Certificate.ReplayGluingRow\
    s.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove106 v07775/EN.Certificate.ReplayG\
    luingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove137 v10600/EN.Certificate\
    .ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove169;v07616/EN.Cer\
    tificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove62 v10392\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove10\
    6 v07854/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove138 v10691/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove169;v07616/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove63 v10300/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove105 v07815/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove138 v10509/EN.Certificate.ReplayGluingRows.Block076.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove169;v06319/EN.Certificate.ReplayGluingRows.Block0\
    76.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove66 v08789/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v09135/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove140 v12072/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove172;v06347/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove66 v08824/\
    EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove10\
    9 v09161/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove140 v12114/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove172;v06368/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove66 v08894/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove109 v09147/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove140 v12125/EN.Certificate.ReplayGluingRows.Block076.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove172;v06242/EN.Certificate.ReplayGluingRows.Block0\
    76.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove66 v08698/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v09118/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove141 v12049/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove173;v06389/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove66 v08873/\
    EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove10\
    9 v09173/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove140 v12120/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove172;v10333/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove71 v13592/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove112 v11236/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove146 v14018/EN.Certificate.ReplayGluingRows.Block076.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove178;v10406/EN.Certificate.ReplayGluingRows.Block0\
    76.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove71 v13592/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove113 v11189/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove146 v13958/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove178;v10380/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove71 v13611/\
    EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove11\
    2 v11250/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove146 v14045/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove178;v10366/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove71 v13559/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove113 v11108/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove146 v13926/EN.Certificate.ReplayGluingRows.Block076.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove178;v10300/EN.Certificate.ReplayGluingRows.Block0\
    76.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove71 v13512/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove112 v11223/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove147 v13999/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove179"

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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template9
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template9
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template9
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template9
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
    ";;;;;v01293 v02049;v02641 v03034;v02675 v02958;v02662 v02958;v02565 v02861;v05421 v08239 v0622\
    1 v08670;v05428 v08267 v06235 v08705;v05416 v08234 v06214 v08663;v05435 v08260 v06242 v08698;v\
    09541 v09988 v12549 v12703;v09553 v09953 v12559 v12696;v09560 v10002 v12559 v12689;v09513 v098\
    27 v12521 v12614;v09548 v09918 v12556 v12685;v07570 v10366 v07828 v10649;v07581 v10319 v07794 \
    v10544;v07577 v10319 v07762 v10586;v07570 v10359 v07828 v10642;v07581 v10288 v07794 v10495;v06\
    263 v08719 v09099 v12030;v06270 v08726 v09118 v12049;v06277 v08754 v09105 v12056;v06214 v0866\
    3 v09094 v12025;v06291 v08740 v09118 v12049;v10314 v13526 v11209 v13978;v10333 v13538 v11176 v\
    13939;v10340 v13545 v11223 v13999;v10319 v13533 v11095 v13907;v10281 v13465 v11203 v13972"

/-- The serialization and relabeling witnesses for row 005 from column 000. -/
noncomputable def Row005From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;v01293/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0000.maskMove11 v02049/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.\
      MaskMoves.Part0000.maskMove25;v02641/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
      b657caa4c1b7.MaskMoves.Part0000.maskMove13 v03034/EN.Certificate.ReplayGluingRows.Block0\
      76.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove28;v02675/EN.Certificate.ReplayGlui\
      ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove13 v02958/EN.Certifica\
      te.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove27;v02662\
      /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
      Move13 v02958/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.\
      Part0000.maskMove28;v02565/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
      b7.MaskMoves.Part0000.maskMove13 v02861/EN.Certificate.ReplayGluingRows.Block076.SharedR\
      owsb657caa4c1b7.MaskMoves.Part0000.maskMove28;v05421/EN.Certificate.ReplayGluingRows.Blo\
      ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove51 v08239/EN.Certificate.ReplayG\
      luingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove98 v06221/EN.Certif\
      icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove128 v0\
      8670/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
      maskMove162;v05428/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
      oves.Part0000.maskMove51 v08267/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657c\
      aa4c1b7.MaskMoves.Part0000.maskMove98 v06235/EN.Certificate.ReplayGluingRows.Block076.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove128 v08705/EN.Certificate.ReplayGluingRo\
      ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove162;v05416/EN.Certificate.\
      ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove50 v08234/EN\
      .Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
      e98 v06214/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0001.maskMove128 v08663/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0001.maskMove162;v05435/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0000.maskMove51 v08260/EN.Certificate.ReplayGluingRows.Bloc\
      k076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove98 v06242/EN.Certificate.ReplayGl\
      uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove128 v08698/EN.Certif\
      icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove162;v0\
      9541/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
      maskMove54 v09988/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMo\
      ves.Part0000.maskMove100 v12549/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657c\
      aa4c1b7.MaskMoves.Part0001.maskMove133 v12703/EN.Certificate.ReplayGluingRows.Block076.S\
      haredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove165;v09553/EN.Certificate.ReplayGluingR\
      ows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove54 v09953/EN.Certificate.\
      ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove100 v12559/E\
      N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
      ve133 v12696/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
      art0001.maskMove165;v09560/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
      b7.MaskMoves.Part0000.maskMove54 v10002/EN.Certificate.ReplayGluingRows.Block076.SharedR\
      owsb657caa4c1b7.MaskMoves.Part0000.maskMove100 v12559/EN.Certificate.ReplayGluingRows.Bl\
      ock076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove132 v12689/EN.Certificate.Repla\
      yGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove165;v09513/EN.Cer\
      tificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove54 \
      v09827/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      0.maskMove100 v12521/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
      kMoves.Part0001.maskMove133 v12614/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0001.maskMove166;v09548/EN.Certificate.ReplayGluingRows.Block07\
      6.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove54 v09918/EN.Certificate.ReplayGluin\
      gRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove100 v12556/EN.Certifica\
      te.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove134 v1268\
      5/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mas\
      kMove166;v07570/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMove\
      s.Part0000.maskMove60 v10366/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0000.maskMove106 v07828/EN.Certificate.ReplayGluingRows.Block076.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove137 v10649/EN.Certificate.ReplayGluingRows\
      .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove169;v07581/EN.Certificate.Re\
      playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove60 v10319/EN.C\
      ertificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove1\
      05 v07794/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part\
      0001.maskMove137 v10544/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.\
      MaskMoves.Part0001.maskMove169;v07577/EN.Certificate.ReplayGluingRows.Block076.SharedRow\
      sb657caa4c1b7.MaskMoves.Part0000.maskMove60 v10319/EN.Certificate.ReplayGluingRows.Block\
      076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove106 v07762/EN.Certificate.ReplayGl\
      uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove137 v10586/EN.Certif\
      icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove169;v0\
      7570/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
      maskMove62 v10359/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMo\
      ves.Part0000.maskMove106 v07828/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657c\
      aa4c1b7.MaskMoves.Part0001.maskMove138 v10642/EN.Certificate.ReplayGluingRows.Block076.S\
      haredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove169;v07581/EN.Certificate.ReplayGluingR\
      ows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove62 v10288/EN.Certificate.\
      ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove106 v07794/E\
      N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
      ve138 v10495/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
      art0001.maskMove169;v06263/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
      b7.MaskMoves.Part0000.maskMove66 v08719/EN.Certificate.ReplayGluingRows.Block076.SharedR\
      owsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v09099/EN.Certificate.ReplayGluingRows.Bl\
      ock076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove140 v12030/EN.Certificate.Repla\
      yGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove172;v06270/EN.Cer\
      tificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove66 \
      v08726/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      0.maskMove109 v09118/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
      kMoves.Part0001.maskMove140 v12049/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0001.maskMove172;v06277/EN.Certificate.ReplayGluingRows.Block07\
      6.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove66 v08754/EN.Certificate.ReplayGluin\
      gRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v09105/EN.Certifica\
      te.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove140 v1205\
      6/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mas\
      kMove172;v06214/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMove\
      s.Part0000.maskMove66 v08663/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0000.maskMove109 v09094/EN.Certificate.ReplayGluingRows.Block076.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove140 v12025/EN.Certificate.ReplayGluingRows\
      .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove172;v06291/EN.Certificate.Re\
      playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove66 v08740/EN.C\
      ertificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove1\
      09 v09118/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part\
      0001.maskMove142 v12049/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.\
      MaskMoves.Part0001.maskMove174;v10314/EN.Certificate.ReplayGluingRows.Block076.SharedRow\
      sb657caa4c1b7.MaskMoves.Part0000.maskMove71 v13526/EN.Certificate.ReplayGluingRows.Block\
      076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove112 v11209/EN.Certificate.ReplayGl\
      uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove146 v13978/EN.Certif\
      icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove178;v1\
      0333/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
      maskMove72 v13538/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMo\
      ves.Part0000.maskMove112 v11176/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657c\
      aa4c1b7.MaskMoves.Part0001.maskMove146 v13939/EN.Certificate.ReplayGluingRows.Block076.S\
      haredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove178;v10340/EN.Certificate.ReplayGluingR\
      ows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove72 v13545/EN.Certificate.\
      ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove112 v11223/E\
      N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
      ve146 v13999/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
      art0001.maskMove178;v10319/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
      b7.MaskMoves.Part0000.maskMove72 v13533/EN.Certificate.ReplayGluingRows.Block076.SharedR\
      owsb657caa4c1b7.MaskMoves.Part0000.maskMove112 v11095/EN.Certificate.ReplayGluingRows.Bl\
      ock076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove146 v13907/EN.Certificate.Repla\
      yGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove178;v10281/EN.Cer\
      tificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove72 \
      v13465/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      0.maskMove112 v11203/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
      kMoves.Part0001.maskMove146 v13972/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0001.maskMove178"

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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template9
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template9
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template9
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template9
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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

end EN.Certificate.ReplayGluingRows.Block076.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block076.Rows000From000

open EN.Certificate.ReplayGluingRows.Block076
    EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 006 starting at column 000. -/
noncomputable def Row006From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;v03262 v03508;v03197 v03443;v03246 v03492;v03197 v03443;v09574 v10009 v09732 v10204;v095\
    86 v10023 v09739 v10211;v09541 v09988 v09713 v10185;v09593 v10016 v09725 v10197;v12826 v13135 \
    v13024 v13383;v12789 v13098 v13017 v13376;v12822 v13131 v12998 v13357;v12789 v13098 v13017 v13\
    376;v12812 v13121 v12979 v13338;v10373 v11243 v10705 v11468;v10293 v11216 v10516 v11441;v1032\
    6 v11236 v10607 v11461;v10380 v11250 v10712 v11475;v10340 v11223 v10565 v11448;v12566 v12735 v\
    12985 v13344;v12538 v12639 v12991 v13350;v12578 v12742 v12998 v13357;v12549 v12703 v12966 v133\
    25;v12582 v12728 v12991 v13350;v14649 v14869 v14869 v15121;v14659 v14862 v14844 v15095;v14666 \
    v14812 v14876 v15114;v14666 v14876 v14812 v15114;v14659 v14844 v14862 v15095"

/-- The serialization and relabeling witnesses for row 006 from column 000. -/
noncomputable def Row006From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;v03262/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove15 v03508/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove29;v03197/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove16 v03443/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove30;v03246/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove16 v03492/EN.Certificate.ReplayGluingRows.Block076.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove30;v03197/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove18 v03443/EN.Certificate.ReplayGluingRows.\
    Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove32;v09574/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove52 v10009/EN.Certificate.Rep\
    layGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove99 v09732/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove130 v10204/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove164;v0\
    9586/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve52 v10023/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove99 v09739/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove130 v10211/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove164;v09541/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove52 v09988/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove99 v09713/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove130 v10185/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove164;v09593/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove52 v10016/EN.Certificate.ReplayG\
    luingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove99 v09725/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove129 v10197/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove163;v12826\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove5\
    6 v13135/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove101 v13024/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove135 v13383/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove167;v12789/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove56 v13098/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove101 v13017/EN.Certificate.ReplayGluingRows.Block076.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove135 v13376/EN.Certificate.ReplayGluingRows.Block0\
    76.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove167;v12822/EN.Certificate.ReplayGluingRow\
    s.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove56 v13131/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove101 v12998/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove135 v13357/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove167;v12789\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove5\
    8 v13098/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove103 v13017/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove136 v13376/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove168;v12812/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove56 v13121/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove101 v12979/EN.Certificate.ReplayGluingRows.Block076.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove135 v13338/EN.Certificate.ReplayGluingRows.Block0\
    76.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove167;v10373/EN.Certificate.ReplayGluingRow\
    s.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove64 v11243/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove107 v10705/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove139 v11468/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove170;v10293\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove6\
    4 v11216/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove107 v10516/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove139 v11441/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove170;v10326/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove64 v11236/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove107 v10607/EN.Certificate.ReplayGluingRows.Block076.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove139 v11461/EN.Certificate.ReplayGluingRows.Block0\
    76.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove170;v10380/EN.Certificate.ReplayGluingRow\
    s.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove64 v11250/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove107 v10712/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove139 v11475/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove170;v10340\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove6\
    5 v11223/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove108 v10565/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove139 v11448/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove171;v12566/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove69 v12735/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove111 v12985/EN.Certificate.ReplayGluingRows.Block076.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove144 v13344/EN.Certificate.ReplayGluingRows.Block0\
    76.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove176;v12538/EN.Certificate.ReplayGluingRow\
    s.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove67 v12639/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove110 v12991/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove144 v13350/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove176;v12578\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove6\
    9 v12742/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove111 v12998/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove144 v13357/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove176;v12549/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove69 v12703/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove110 v12966/EN.Certificate.ReplayGluingRows.Block076.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove144 v13325/EN.Certificate.ReplayGluingRows.Block0\
    76.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove176;v12582/EN.Certificate.ReplayGluingRow\
    s.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove69 v12728/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove110 v12991/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove145 v13350/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove177;v14649\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove7\
    3 v14869/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove114 v14869/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove149 v15121/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove180;v14659/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove73 v14862/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove114 v14844/EN.Certificate.ReplayGluingRows.Block076.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove149 v15095/EN.Certificate.ReplayGluingRows.Block0\
    76.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove181;v14666/EN.Certificate.ReplayGluingRow\
    s.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove73 v14812/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove114 v14876/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove148 v15114/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove180;v14666\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove7\
    7 v14876/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove115 v14812/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove149 v15114/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove181;v14659/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove79 v14844/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove114 v14862/EN.Certificate.ReplayGluingRows.Block076.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove149 v15095/EN.Certificate.ReplayGluingRows.Block0\
    76.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove180"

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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
    ";;;;;;;v03147 v03393;v03176 v03422;v03163 v03409;v09581 v09960 v09699 v10171;v09593 v0997\
      4 v09685 v10157;v09553 v09953 v09692 v10164;v09586 v09967 v09678 v10150;v12789 v13098 v1\
      2922 v13281;v12780 v13089 v12908 v13267;v12773 v13082 v12901 v13260;v12785 v13094 v1291\
      5 v13274;v12766 v13075 v12894 v13253;v10387 v11156 v10670 v11381;v10293 v11135 v10502 v1\
      1360;v10340 v11149 v10593 v11374;v10392 v11163 v10677 v11388;v10326 v11142 v10551 v11367\
      \x3bv12573 v12717 v12941 v13300;v12538 v12632 v12947 v13306;v12582 v12728 v12954 v13313;\
      v12559 v12696 v12935 v13294;v12578 v12724 v12947 v13306;v14654 v14773 v14819 v15009;v146\
      59 v14759 v14794 v14995;v14666 v14752 v14812 v14988;v14675 v14766 v14801 v15002;v14670 v\
      14745 v14805 v14981"

/-- The serialization and relabeling witnesses for row 007 from column 000. -/
noncomputable def Row007From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;v03147/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove15 v03393/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove29;v03176/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove15 v03422/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove29;v03163/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove15 v03409/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove29;v09581/EN.Certificate.ReplayGluingRows.Block0\
    76.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove53 v09960/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove99 v09699/EN.Certificate.ReplayGlu\
    ingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove129 v10171/EN.Certificate.R\
    eplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove163;v09593/EN.Certi\
    ficate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove53 v09974/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove99 v\
    09685/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
    ove129 v10157/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove163;v09553/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0000.maskMove52 v09953/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove99 v09692/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove129 v10164/EN.Certificate.ReplayGluingRows.Block076.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0001.maskMove163;v09586/EN.Certificate.ReplayGluingRows.Block076.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove53 v09967/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove99 v09678/EN.Certificate.ReplayGluingR\
    ows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove129 v10150/EN.Certificate.Repla\
    yGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove163;v12789/EN.Certifica\
    te.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v13098/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove102 v129\
    22/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    135 v13281/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove167;v12780/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove56 v13089/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove101 v12908/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0001.maskMove135 v13267/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0001.maskMove167;v12773/EN.Certificate.ReplayGluingRows.Block076.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v13082/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove102 v12901/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove135 v13260/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove167;v12785/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove58 v13094/EN.Cer\
    tificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove103 v1291\
    5/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove1\
    35 v13274/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove167;v12766/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove57 v13075/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove102 v12894/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove135 v13253/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove167;v10387/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove65 v11156/EN.Certificate.ReplayGluingRows.Block0\
    76.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove107 v10670/EN.Certificate.ReplayGluingRow\
    s.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove139 v11381/EN.Certificate.ReplayG\
    luingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove170;v10293/EN.Certificate\
    .ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove65 v11135/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove107 v10502\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove13\
    9 v11360/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove170;v10340/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove64 v11149/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove107 v10593/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove139 v11374/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove170;v10392/EN.Certificate.ReplayGluingRows.Block076.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove65 v11163/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove107 v10677/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove139 v11388/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove170;v10326/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove65 v11142/EN.Certi\
    ficate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove107 v10551/\
    EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove13\
    9 v11367/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove170;v12573/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove70 v12717/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove111 v12941/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove144 v13300/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove176;v12538/EN.Certificate.ReplayGluingRows.Block076.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove68 v12632/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove110 v12947/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove144 v13306/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove176;v12582/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove70 v12728/EN.Certi\
    ficate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove111 v12954/\
    EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove14\
    4 v13313/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove176;v12559/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove69 v12696/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove110 v12935/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove144 v13294/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove176;v12578/EN.Certificate.ReplayGluingRows.Block076.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove70 v12724/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove111 v12947/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove145 v13306/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove177;v14654/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove74 v14773/EN.Certi\
    ficate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove115 v14819/\
    EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove14\
    8 v15009/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove180;v14659/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove74 v14759/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove115 v14794/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove148 v14995/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove180;v14666/EN.Certificate.ReplayGluingRows.Block076.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove74 v14752/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove115 v14812/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove148 v14988/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove180;v14675/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove74 v14766/EN.Certi\
    ficate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove115 v14801/\
    EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove14\
    8 v15002/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove180;v14670/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove74 v14745/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove115 v14805/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove148 v14981/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove180"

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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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

end EN.Certificate.ReplayGluingRows.Block076.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block076.Rows008From000

open EN.Certificate.ReplayGluingRows.Block076
    EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 008 starting at column 000. -/
noncomputable def Row008From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;v03234 v03480;v03176 v03422;v09553 v09925 v09685 v10157;v09567 v09939 v09699 v10171;v0\
    9548 v09918 v09678 v10150;v09560 v09932 v09692 v10164;v12812 v13121 v12954 v13313;v12766 v1307\
    5 v12947 v13306;v12806 v13115 v12941 v13300;v12766 v13075 v12947 v13306;v12802 v13111 v12935 v\
    13294;v10392 v11189 v10691 v11414;v10300 v11176 v10509 v11401;v10347 v11183 v10600 v11408;v104\
    06 v11189 v10698 v11414;v10333 v11176 v10558 v11401;v12559 v12689 v12901 v13260;v12521 v12614 \
    v12908 v13267;v12549 v12703 v12922 v13281;v12556 v12685 v12894 v13253;v12559 v12696 v12915 v13\
    274;v14670 v14851 v14851 v15040;v14681 v14837 v14833 v15026;v14659 v14794 v14844 v15033;v1465\
    9 v14844 v14794 v15033;v14681 v14833 v14837 v15026"

/-- The serialization and relabeling witnesses for row 008 from column 000. -/
noncomputable def Row008From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;v03234/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    000.maskMove15 v03480/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0000.maskMove29;v03176/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove18 v03422/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove32;v09553/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove53 v09925/EN.Certificate.ReplayGluingRows.Block076.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove99 v09685/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove130 v10157/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove164;v09567/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove53 v09939/EN.Certificate\
    .ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove99 v09699/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove130 v10171\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove16\
    4;v09548/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove53 v09918/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove99 v09678/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove130 v10150/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove164;v09560/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove53 v09932/EN.Certificate.ReplayGluingRows.Block076.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove99 v09692/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove130 v10164/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove164;v12812/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v13121/EN.Certificate.Rep\
    layGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove102 v12954/EN.Certifi\
    cate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove135 v13313/EN\
    .Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove167;v\
    12766/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove56 v13075/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove101 v12947/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove135 v13306/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove167;v12806/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove57 v13115/EN.Certificate.ReplayGluingRows.Block076.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove102 v12941/EN.Certificate.ReplayGluingRows.Block076.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove135 v13300/EN.Certificate.ReplayGluingRows.Bl\
    ock076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove167;v12766/EN.Certificate.ReplayGluin\
    gRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove58 v13075/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove103 v12947/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove136 v13306/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove168;v1\
    2802/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve56 v13111/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove101 v12935/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove135 v13294/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove167;v10392/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove64 v11189/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove107 v10691/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove139 v11414/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove170;v10300/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove65 v11176/EN.Certificate.Repla\
    yGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove107 v10509/EN.Certifica\
    te.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove139 v11401/EN.C\
    ertificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove170;v10\
    347/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
    e64 v11183/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove107 v10600/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove139 v11408/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove170;v10406/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove65 v11189/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove108 v10698/EN.Certificate.ReplayGluingRows.Block076.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove139 v11414/EN.Certificate.ReplayGluingRows.Bloc\
    k076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove171;v10333/EN.Certificate.ReplayGluingR\
    ows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove65 v11176/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove108 v10558/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove139 v11401/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove171;v125\
    59/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    70 v12689/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove111 v12901/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0001.maskMove144 v13260/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0001.maskMove176;v12521/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove67 v12614/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove110 v12908/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove144 v13267/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove176;v12549/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove67 v12703/EN.Certificate.ReplayG\
    luingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove111 v12922/EN.Certificate\
    .ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove144 v13281/EN.Cer\
    tificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove176;v1255\
    6/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove7\
    0 v12685/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove111 v12894/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove144 v13253/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove176;v12559/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove67 v12696/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove111 v12915/EN.Certificate.ReplayGluingRows.Block076.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove144 v13274/EN.Certificate.ReplayGluingRows.Block0\
    76.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove176;v14670/EN.Certificate.ReplayGluingRow\
    s.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove73 v14851/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove115 v14851/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove148 v15040/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove180;v14681\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove7\
    3 v14837/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove115 v14833/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove148 v15026/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove181;v14659/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove75 v14794/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove114 v14844/EN.Certificate.ReplayGluingRows.Block076.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove148 v15033/EN.Certificate.ReplayGluingRows.Block0\
    76.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove180;v14659/EN.Certificate.ReplayGluingRow\
    s.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove77 v14844/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove115 v14794/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove149 v15033/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove181;v14681\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove7\
    8 v14833/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove115 v14837/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove148 v15026/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove180"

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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
    ";;;;;;;;;v03147 v03393;v09520 v09834 v09645 v10091;v09527 v09848 v09659 v10105;v09513 v09\
      827 v09638 v10084;v09527 v09841 v09652 v10098;v12789 v13098 v12922 v13281;v12785 v13094 \
      v12915 v13274;v12773 v13082 v12901 v13260;v12780 v13089 v12908 v13267;v12766 v13075 v128\
      94 v13253;v10359 v11108 v10642 v11333;v10288 v11095 v10495 v11320;v10319 v11102 v10586 v\
      11327;v10366 v11108 v10649 v11333;v10319 v11095 v10544 v11320;v12528 v12621 v12855 v1317\
      0;v12535 v12628 v12861 v13176;v12538 v12639 v12868 v13183;v12521 v12614 v12849 v13164;v1\
      2538 v12632 v12861 v13176;v14654 v14819 v14773 v15009;v14670 v14805 v14745 v14981;v1467\
      5 v14801 v14766 v15002;v14666 v14812 v14752 v14988;v14659 v14794 v14759 v14995"

/-- The serialization and relabeling witnesses for row 009 from column 000. -/
noncomputable def Row009From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;v03147/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove17 v03393/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove31;v09520/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove52 v09834/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove99 v09645/EN.Certificate.ReplayGluingRows.Block076.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0001.maskMove130 v10091/EN.Certificate.ReplayGluingRows.Block076.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove164;v09527/EN.Certificate.ReplayGluingRows.Bl\
    ock076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove52 v09848/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove99 v09659/EN.Certificate.Repla\
    yGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove130 v10105/EN.Certifica\
    te.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove164;v09513/EN.C\
    ertificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove52 v098\
    27/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    99 v09638/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove130 v10084/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0001.maskMove164;v09527/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove53 v09841/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove99 v09652/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove130 v10098/EN.Certificate.ReplayGluingRows.Block076.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove164;v12789/EN.Certificate.ReplayGluingRows.Block0\
    76.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove59 v13098/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove104 v12922/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove136 v13281/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove168;v12785/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove56 v13094/\
    EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove10\
    1 v12915/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove136 v13274/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove168;v12773/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove59 v13082/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove104 v12901/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove136 v13260/EN.Certificate.ReplayGluingRows.Block076.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove168;v12780/EN.Certificate.ReplayGluingRows.Block0\
    76.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove58 v13089/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove103 v12908/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove136 v13267/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove168;v12766/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove59 v13075/\
    EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove10\
    4 v12894/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove136 v13253/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove168;v10359/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove64 v11108/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove107 v10642/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove139 v11333/EN.Certificate.ReplayGluingRows.Block076.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove170;v10288/EN.Certificate.ReplayGluingRows.Block0\
    76.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove65 v11095/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove107 v10495/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove139 v11320/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove170;v10319/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove64 v11102/\
    EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove10\
    7 v10586/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove139 v11327/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove170;v10366/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove64 v11108/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove108 v10649/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove139 v11333/EN.Certificate.ReplayGluingRows.Block076.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove171;v10319/EN.Certificate.ReplayGluingRows.Block0\
    76.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove65 v11095/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove108 v10544/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove139 v11320/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove171;v12528/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove69 v12621/\
    EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove11\
    1 v12855/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove144 v13170/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove176;v12535/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove70 v12628/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove111 v12861/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove144 v13176/EN.Certificate.ReplayGluingRows.Block076.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove176;v12538/EN.Certificate.ReplayGluingRows.Block0\
    76.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove69 v12639/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove111 v12868/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove144 v13183/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove176;v12521/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove69 v12614/\
    EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove11\
    1 v12849/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove144 v13164/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove176;v12538/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove70 v12632/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove111 v12861/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove145 v13176/EN.Certificate.ReplayGluingRows.Block076.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove177;v14654/EN.Certificate.ReplayGluingRows.Block0\
    76.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove79 v14819/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove115 v14773/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove148 v15009/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove181;v14670/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove81 v14805/\
    EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove11\
    5 v14745/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove148 v14981/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove181;v14675/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove76 v14801/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove115 v14766/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove148 v15002/EN.Certificate.ReplayGluingRows.Block076.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove181;v14666/EN.Certificate.ReplayGluingRows.Block0\
    76.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove80 v14812/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove115 v14752/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove148 v14988/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove181;v14659/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove80 v14794/\
    EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove11\
    5 v14759/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove148 v14995/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove181"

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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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

end EN.Certificate.ReplayGluingRows.Block076.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block076.Rows008From000

open EN.Certificate.ReplayGluingRows.Block076
    EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 010 starting at column 000. -/
noncomputable def Row010From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;v18207 v25628 v19032 v25999 v19032 v25999 v20812 v30309 v18620 v25847 v19522 v2\
      6737 v19522 v26737 v20938 v30756;v18208 v25629 v19034 v26003 v19037 v26005 v20814 v3031\
      1 v18622 v25850 v19525 v26741 v19528 v26743 v20941 v30759;v18202 v25622 v19026 v25992 v1\
      9019 v25984 v20808 v30304 v18614 v25840 v19515 v26729 v19507 v26720 v20933 v30750;v1820\
      9 v25631 v19035 v26004 v19036 v26001 v20813 v30310 v18623 v25849 v19526 v26740 v19527 v2\
      6742 v20940 v30758;v27410 v27552 v32153 v32264 v27500 v27680 v33113 v35044 v28265 v3219\
      5 v32204 v38180 v28352 v32316 v33155 v38220;v27411 v27532 v32154 v32261 v27491 v27671 v3\
      3115 v35023 v28270 v32184 v32206 v38172 v28356 v32305 v33157 v38211;v27414 v27547 v3214\
      6 v32249 v27502 v27682 v33106 v35043 v28271 v32199 v32186 v38175 v28355 v32320 v33148 v3\
      8223;v27400 v27517 v32152 v32258 v27470 v27641 v33110 v35017 v28257 v32160 v32201 v3815\
      1 v28347 v32271 v33152 v38187;v27406 v27538 v32134 v32263 v27485 v27665 v33092 v35031 v2\
      8269 v32169 v32171 v38161 v28354 v32290 v33134 v38196;v20109 v28468 v20229 v28699 v2109\
      5 v31403 v21185 v31537 v20159 v28578 v20307 v28831 v21129 v31470 v21228 v31589;v20111 v2\
      8453 v20221 v28684 v21099 v31389 v21178 v31528 v20151 v28563 v20299 v28816 v21121 v3143\
      5 v21210 v31566;v20106 v28446 v20215 v28677 v21098 v31386 v21176 v31526 v20145 v28556 v2\
      0293 v28809 v21126 v31443 v21215 v31572;v20110 v28464 v20230 v28695 v21091 v31393 v2118\
      1 v31532 v20160 v28574 v20308 v28827 v21128 v31465 v21227 v31587;v20112 v28438 v20222 v2\
      8669 v21094 v31380 v21172 v31521 v20152 v28548 v20300 v28801 v21114 v31426 v21204 v31559\
      \x3bv22160 v25755 v26078 v28187 v22726 v26561 v30498 v34904 v22898 v30432 v26993 v36790 \
      v23256 v30908 v30990 v37890;v22163 v25756 v26081 v28173 v22730 v26562 v30502 v34877 v229\
      02 v30433 v26997 v36794 v23260 v30910 v30995 v37893;v22164 v25758 v26079 v28178 v22732 v\
      26567 v30500 v34903 v22901 v30437 v26994 v36792 v23261 v30914 v30993 v37896;v22147 v2574\
      0 v26071 v28185 v22711 v26544 v30487 v34883 v22887 v30419 v26985 v36781 v23243 v30893 v3\
      0977 v37875;v22165 v25760 v26083 v28188 v22731 v26565 v30499 v34891 v22902 v30433 v2699\
      5 v36791 v23260 v30910 v30992 v37891;v28450 v37051 v29744 v37125 v31382 v38816 v33569 v3\
      9324 v29101 v37301 v29851 v37429 v31738 v39011 v33725 v39675;v28453 v37052 v29729 v3711\
      7 v31389 v38817 v33551 v39303 v29105 v37283 v29842 v37418 v31746 v38990 v33707 v39654;v2\
      8456 v37048 v29746 v37124 v31390 v38819 v33573 v39327 v29108 v37303 v29853 v37431 v3174\
      7 v39014 v33729 v39678;v28451 v37042 v29705 v37102 v31388 v38810 v33534 v39294 v29103 v3\
      7275 v29827 v37411 v31745 v38981 v33690 v39645;v28435 v37044 v29740 v37122 v31377 v3879\
      8 v33558 v39311 v29084 v37290 v29847 v37424 v31732 v38998 v33714 v39662"

/-- Consecutive entries of Row010From000Witnesses, part 0. -/
noncomputable def Row010From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;v18207/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Par\
    t0001.maskMove183 v25628/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove222 v19032/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove255 v25999/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove281 v19032/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove302 v25999/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove331 v20812/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove352 v30309/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove402 v18620/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove444 v25847/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove478 v195\
    22/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    506 v26737/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove529 v19522/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove552 v26737/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove587 v20938/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove609 v30756/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0005.maskMove657;v18208/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove182 v25629/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove222 v19034/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v26003/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v19037/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove302 v26005/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove331 v2\
    0814/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve353 v30311/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove403 v18622/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove443 v25850/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove477 v19525/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove506 v26741/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove529 v19528/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove552 v26743/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove587 v20941/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove610 v30759/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove658;v18202/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove183 v25622/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove223 \
    v19026/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move255 v25992/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove281 v19019/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove302 v25984/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove331 v20808/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove354 v30304/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove404 v18614/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove444 v25840/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove478 v19515/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove506 v26729/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove529 v19507/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove552 v26720\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove58\
    7 v20933/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove611 v30750/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0005.maskMove659;v18209/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove182 v25631/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove223 v19035/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove255 v26004/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v19036/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove302 v26001/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove331 v20813/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove355 v30310/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove405 v18623/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove443 v258\
    49/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    477 v19526/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove506 v26740/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove529 v19527/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove552 v26742/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove587 v20940/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove612 v30758/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0005.maskMove660;v27410/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove185 v27552/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove224 v32153/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove257 v32264/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove282 v27500/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove303 v2\
    7680/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve332 v33113/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove356 v35044/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove406 v28265/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove446 v32195/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove479 v32204/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove507 v38180/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove531 v28352/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove553 v32316/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove588 v33155/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove613 v38220/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove661;v27411/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove185 \
    v27532/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move224 v32154/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove257 v32261/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove282 v27491/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove303 v27671/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove332 v33115/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove356 v35023/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove406 v28270/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove446 v32184/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove479 v32206/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove507 v38172/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove531 v28356\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove55\
    3 v32305/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove588 v33157/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove613 v38211/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0005.maskMove661;v27414/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove185 v27547/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove224 v32146/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove257 v32249/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove282 v27502/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove303 v27682/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove332 v33106/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove357 v35043/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove407 v282\
    71/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    446 v32199/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove479 v32186/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove507 v38175/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove530 v28355/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove553 v32320/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove588 v33148/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove614 v38223/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove662;v27400/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove185 v27517/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove224 v32152/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove257 v32258/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove282 v2\
    7470/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve303 v27641/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove332 v33110/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove356 v35017/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove406 v28257/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove446 v32160/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove479 v32201/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove507 v38151/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove531 v28347/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove553 v32271/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove588 v33152/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove613 v38187/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove661;\
    v27406/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move184 v27538/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove224 v32134/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove257 v32263/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove282 v27485/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove303 v27665/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove332 v33092/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove357 v35031/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove407 v28269/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove446 v32169/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove479 v32171/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove507 v38161\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove53\
    1 v28354/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove553 v32290/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove588 v33134/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove614 v38196/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0005.maskMove662;v20109/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove190 v28468/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v20229/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove260 v28699/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove285 v21095/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove308 v31403/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove336 v21185/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove367 v315\
    37/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    417 v20159/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove451 v28578/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove484 v20307/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove510 v28831/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove534 v21129/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove556 v31470/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove591 v21228/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove622 v31589/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove670"

/-- Consecutive entries of Row010From000Witnesses, part 1. -/
noncomputable def Row010From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v20111/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove190 v28453/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v20221/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove260 v2\
    8684/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve285 v21099/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove308 v31389/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove335 v21178/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove365 v31528/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove415 v20151/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove451 v28563/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove484 v20299/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove510 v28816/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove534 v21121/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove557 v31435/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove591 v21210/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove622 \
    v31566/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.mask\
    Move670;v20106/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove191 v28446/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove229 v20215/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove260 v28677/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove285 v21098/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove311 v31386/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove336 v21176/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove367 v31526/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove417 v20145/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove451 v28556/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove484 v20293\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove51\
    0 v28809/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove534 v21126/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove557 v31443/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove591 v21215/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove622 v31572/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0005.maskMove670;v20110/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove190 v28464/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v20230/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove260 v28695/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove285 v21091/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove308 v31393/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove336 v211\
    81/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    368 v31532/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove418 v20160/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove451 v28574/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove484 v20308/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove510 v28827/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove534 v21128/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove556 v31465/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove591 v21227/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove623 v31587/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove671;v20112/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove190 v28438/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v2\
    0222/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve261 v28669/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove285 v21094/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove311 v31380/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove336 v21172/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove368 v31521/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove418 v20152/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove452 v28548/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove484 v20300/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove511 v28801/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove534 v21114/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove557 v31426/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove591 \
    v21204/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move623 v31559/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    005.maskMove671;v22160/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove201 v25755/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove234 v26078/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove267 v28187/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove289 v22726/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 v26561/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove339 v30498/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove378 v34904/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove424 v22898/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove456 v30432\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove48\
    9 v26993/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove516 v36790/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove538 v23256/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove562 v30908/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove594 v30990/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove633 v37890/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0005.maskMove677;v22163/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove201 v25756/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v26081/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v28173/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove289 v22730/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 v265\
    62/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    339 v30502/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove378 v34877/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove424 v22902/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove456 v30433/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove489 v26997/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove515 v36794/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove539 v23260/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove562 v30910/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove594 v30995/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove633 v37893/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove677;v22164/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove201 v2\
    5758/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve234 v26079/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove267 v28178/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove289 v22732/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove318 v26567/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove339 v30500/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove379 v34903/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove425 v22901/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove456 v30437/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove489 v26994/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove515 v36792/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove538 v23261/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove562 \
    v30914/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move594 v30993/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove634 v37896/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0005.maskMove678;v22147/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove201 v25740/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove234 v26071/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v28185/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove289 v22711/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 v26544/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove339 v30487/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove378 v34883/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove424 v22887\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove45\
    6 v30419/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove489 v26985/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove516 v36781/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove539 v23243/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove562 v30893/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove594 v30977/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove633 v37875/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove677;v22165/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove201 v25760/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v26083/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v28188/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove289 v227\
    31/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    318 v26565/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove339 v30499/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove379 v34891/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove425 v22902/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove457 v30433/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove490 v26995/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove516 v36791/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove539 v23260/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove563 v30910/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove595 v30992/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove634 v37891/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove678;v2\
    8450/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve208 v37051/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove239 v29744/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove271 v37125/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove293 v31382/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove322 v38816/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove342 v33569/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v39324/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v29101/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove466 v37301/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove495 v29851/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove520 v37429/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove542 \
    v31738/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move572 v39011/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove600 v33725/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove638 v39675/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0005.maskMove682"

/-- Consecutive entries of Row010From000Witnesses, part 2. -/
noncomputable def Row010From000WitnessesChunk2 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v28453/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove208 v37052/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove239 v29729/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove271 v37117/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove293 v31389/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove322 v38817/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove342 v33551/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v39303\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove42\
    9 v29105/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove466 v37283/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove495 v29842/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove520 v37418/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove542 v31746/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove572 v38990/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove600 v33707/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove638 v39654/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove682;v28456/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove208 v37048/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove237 v29746/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove271 v371\
    24/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    292 v31390/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove322 v38819/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove342 v33573/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove383 v39327/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove429 v29108/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove466 v37303/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove495 v29853/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove519 v37431/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove543 v31747/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove572 v39014/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove600 v33729/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove638 v3\
    9678/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMo\
    ve682;v28451/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove208 v37042/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove240 v29705/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove271 v37102/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove293 v31388/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove322 v38810/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove343 v33534/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v39294/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v29103/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove466 v37275/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove495 v29827/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove519 \
    v37411/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move542 v31745/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove572 v38981/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove600 v33690/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove638 v39645/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0005.maskMove682;v28435/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove208 v37044/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove239 v29740/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove271 v37122/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove293 v31377/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove322 v38798/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove342 v33558\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove38\
    3 v39311/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove429 v29084/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove466 v37290/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove495 v29847/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove520 v37424/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove543 v31732/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove572 v38998/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove600 v33714/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove638 v39662/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove682"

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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
    ";;;;;;;;;;;v18212 v25633 v19046 v26023 v19046 v26023 v20822 v30321 v18629 v25862 v19543 v2676\
    5 v19543 v26765 v20952 v30773;v18203 v25623 v19031 v25998 v19021 v25988 v20811 v30307 v18616 v\
    25843 v19521 v26735 v19510 v26724 v20937 v30754;v18213 v25635 v19049 v26025 v19045 v26014 v208\
    20 v30318 v18630 v25859 v19546 v26761 v19542 v26764 v20950 v30770;v27412 v27543 v32150 v32254 \
    v27501 v27681 v33106 v35043 v28267 v32197 v32197 v38181 v28334 v32318 v33148 v38223;v27412 v27\
    529 v32150 v32252 v27492 v27672 v33108 v35022 v28271 v32186 v32199 v38175 v28338 v32307 v3315\
    0 v38214;v27416 v27541 v32144 v32245 v27505 v27685 v33104 v35042 v28270 v32206 v32184 v38172 v\
    28337 v32327 v33146 v38232;v27401 v27514 v32149 v32251 v27471 v27642 v33105 v35016 v28260 v321\
    62 v32196 v38156 v28333 v32273 v33147 v38190;v27407 v27535 v32132 v32253 v27486 v27666 v33090 \
    v35030 v28269 v32171 v32169 v38161 v28336 v32292 v33132 v38201;v20113 v28470 v20232 v28701 v21\
    097 v31404 v21186 v31538 v20162 v28580 v20310 v28833 v21125 v31461 v21224 v31583;v20114 v2845\
    5 v20224 v28686 v21098 v31386 v21176 v31526 v20154 v28565 v20302 v28818 v21118 v31432 v21208 v\
    31564;v20108 v28448 v20217 v28679 v21099 v31389 v21178 v31528 v20147 v28558 v20295 v28811 v211\
    23 v31440 v21213 v31570;v20113 v28466 v20232 v28697 v21093 v31396 v21184 v31535 v20162 v28576 \
    v20310 v28829 v21124 v31459 v21223 v31582;v20114 v28440 v20224 v28671 v21094 v31380 v21172 v31\
    521 v20154 v28550 v20302 v28803 v21111 v31423 v21201 v31556;v22161 v25757 v26080 v28182 v2272\
    8 v26566 v30500 v34903 v22899 v30435 v26996 v36795 v23258 v30912 v30993 v37896;v22168 v25763 v\
    26092 v28171 v22741 v26573 v30514 v34876 v22907 v30441 v27011 v36815 v23270 v30924 v31012 v379\
    14;v22169 v25769 v26086 v28176 v22743 v26592 v30512 v34902 v22906 v30452 v27002 v36809 v23272 \
    v30935 v31010 v37923;v22148 v25742 v26073 v28181 v22713 v26549 v30489 v34882 v22888 v30422 v26\
    990 v36789 v23245 v30897 v30980 v37881;v22170 v25771 v26094 v28183 v22742 v26588 v30507 v3489\
    0 v22908 v30442 v27007 v36803 v23271 v30925 v31005 v37905;v28454 v37053 v29745 v37126 v31385 v\
    38821 v33571 v39329 v29106 v37305 v29852 v37432 v31742 v39016 v33727 v39680;v28469 v37054 v297\
    30 v37120 v31401 v38822 v33553 v39308 v29128 v37287 v29843 v37421 v31763 v38995 v33709 v39659;\
    v28474 v37044 v29749 v37122 v31402 v38828 v33580 v39341 v29133 v37312 v29855 v37438 v31764 v39\
    028 v33736 v39692;v28460 v37039 v29706 v37106 v31400 v38815 v33536 v39299 v29119 v37279 v2982\
    8 v37415 v31762 v38986 v33692 v39650;v28439 v37048 v29741 v37124 v31379 v38805 v33560 v39316 v\
    29089 v37294 v29848 v37428 v31735 v39003 v33716 v39667"

/-- Consecutive entries of Row011From000Witnesses, part 0. -/
noncomputable def Row011From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;v18212/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMove\
    s.Pa\
    rt0001.maskMove183 v25633/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0001.maskMove222 v19046/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0001.maskMove255 v26023/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0002.maskMove281 v19046/EN.Certificate.ReplayGluingRows.Block076.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0002.maskMove302 v26023/EN.Certificate.ReplayGluingRows.Bloc\
    k076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove331 v20822/EN.Certificate.ReplayGluingR\
    ows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove352 v30321/EN.Certificate.Repla\
    yGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove402 v18629/EN.Certifica\
    te.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove444 v25862/EN.C\
    ertificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove478 v19\
    543/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMov\
    e506 v26765/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004\
    .maskMove529 v19543/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0004.maskMove552 v26765/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0004.maskMove587 v20952/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0004.maskMove609 v30773/EN.Certificate.ReplayGluingRows.Block076.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0005.maskMove657;v18203/EN.Certificate.ReplayGluingRows.Block076.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove183 v25623/EN.Certificate.ReplayGluingRows.Bl\
    ock076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove223 v19031/EN.Certificate.ReplayGluin\
    gRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v25998/EN.Certificate.Rep\
    layGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v19021/EN.Certifi\
    cate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove302 v25988/EN\
    .Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove331 v\
    20811/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskM\
    ove354 v30307/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    03.maskMove404 v18616/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0003.maskMove444 v25843/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0003.maskMove478 v19521/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0003.maskMove506 v26735/EN.Certificate.ReplayGluingRows.Block076.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0004.maskMove529 v19510/EN.Certificate.ReplayGluingRows.Block076\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove552 v26724/EN.Certificate.ReplayGluingRows.\
    Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove587 v20937/EN.Certificate.ReplayGlu\
    ingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove611 v30754/EN.Certificate.R\
    eplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove659;v18213/EN.Certi\
    ficate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove183 v25635/\
    EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove22\
    3 v19049/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove255 v26025/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove281 v19045/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove302 v26014/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove331 v20820/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove355 v30318/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove405 v18630/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove444 v25859/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove477 v19546/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove506 v26761/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove529 v19542/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove552 v267\
    64/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    587 v20950/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove612 v30770/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0005.maskMove660;v27412/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove185 v27543/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove224 v32150/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove257 v32254/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove282 v27501/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove303 v27681/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove332 v33106/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove356 v35043/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove406 v28267/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove445 v3\
    2197/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve479 v32197/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove507 v38181/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove530 v28334/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove553 v32318/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove588 v33148/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove613 v38223/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove661;v27412/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove184 v27529/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove224 v32150/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 v32252/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove282 v27492/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove303 \
    v27672/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move332 v33108/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove356 v35022/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove406 v28271/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove445 v32186/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove479 v32199/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove507 v38175/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove531 v28338/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove553 v32307/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove588 v33150/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove613 v38214/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove661;v27416\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove18\
    4 v27541/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove224 v32144/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove257 v32245/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove282 v27505/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove303 v27685/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove332 v33104/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove356 v35042/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove406 v28270/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove445 v32206/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove479 v32184/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove507 v38172/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove530 v283\
    37/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    553 v32327/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove588 v33146/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove613 v38232/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0005.maskMove661;v27401/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove185 v27514/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove224 v32149/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove257 v32251/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove282 v27471/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove303 v27642/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove332 v33105/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove356 v35016/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove406 v2\
    8260/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve446 v32162/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove479 v32196/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove507 v38156/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove531 v28333/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove553 v32273/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove588 v33147/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove613 v38190/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove661;v27407/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove184 v27535/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove224 v32132/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove257 v32253/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove282 \
    v27486/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move303 v27666/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove332 v33090/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove357 v35030/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove407 v28269/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove445 v32171/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove479 v32169/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove507 v38161/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove530 v28336/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove553 v32292/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove588 v33132/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove614 v38201\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove66\
    2;v20113/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove190 v28470/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove229 v20232/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove260 v28701/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove285 v21097/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove308 v31404/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove336 v21186/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove367 v31538/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove417 v20162/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove451 v28580/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove484 v20310/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove510 v288\
    33/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    534 v21125/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove556 v31461/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove591 v21224/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove622 v31583/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0005.maskMove670;v20114/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove191 v28455/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v20224/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove260 v28686/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove285 v21098/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove309 v31386/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove335 v21176/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove365 v3\
    1526/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve415 v20154/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove451 v28565/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove484 v20302/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove510 v28818/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove534 v21118/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove557 v31432/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove591 v21208/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove622 v31564/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove670"

/-- Consecutive entries of Row011From000Witnesses, part 1. -/
noncomputable def Row011From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v20108/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove191 v28448/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v20217/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove260 \
    v28679/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move285 v21099/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove306 v31389/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove336 v21178/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove367 v31528/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove417 v20147/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove451 v28558/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove484 v20295/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove510 v28811/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove534 v21123/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove556 v31440/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove591 v21213\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove62\
    2 v31570/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.ma\
    skMove670;v20113/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove192 v28466/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove229 v20232/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove261 v28697/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove285 v21093/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove308 v31396/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove336 v21184/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove368 v31535/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove418 v20162/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove452 v28576/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove484 v203\
    10/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    511 v28829/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove534 v21124/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove556 v31459/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove591 v21223/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove623 v31582/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0005.maskMove671;v20114/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove193 v28440/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v20224/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove261 v28671/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove285 v21094/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove309 v31380/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove335 v2\
    1172/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve366 v31521/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove416 v20154/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove452 v28550/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove484 v20302/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove511 v28803/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove534 v21111/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove557 v31423/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove591 v21201/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove623 v31556/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove671;v22161/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove201 v25757/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 \
    v26080/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move267 v28182/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove289 v22728/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove318 v26566/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove339 v30500/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove378 v34903/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove424 v22899/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove456 v30435/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove489 v26996/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove516 v36795/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove538 v23258/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove562 v30912\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove59\
    4 v30993/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove633 v37896/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0005.maskMove677;v22168/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove201 v25763/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove234 v26092/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove267 v28171/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove289 v22741/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 v26573/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove339 v30514/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove378 v34876/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove424 v22907/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove456 v304\
    41/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    489 v27011/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove515 v36815/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove539 v23270/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove562 v30924/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove594 v31012/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove633 v37914/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0005.maskMove677;v22169/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove201 v25769/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v26086/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v28176/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove289 v22743/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 v2\
    6592/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve339 v30512/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove378 v34902/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove424 v22906/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove456 v30452/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove489 v27002/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove515 v36809/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove538 v23272/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove562 v30935/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove594 v31010/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove633 v37923/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove677;v22148/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove201 \
    v25742/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move234 v26073/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove267 v28181/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove289 v22713/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove318 v26549/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove339 v30489/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove378 v34882/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove424 v22888/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove456 v30422/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove489 v26990/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove516 v36789/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove539 v23245\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove56\
    2 v30897/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove594 v30980/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove633 v37881/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0005.maskMove677;v22170/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove201 v25771/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove234 v26094/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v28183/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove289 v22742/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 v26588/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove339 v30507/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove379 v34890/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove425 v229\
    08/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    456 v30442/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove490 v27007/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove516 v36803/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove539 v23271/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove562 v30925/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove595 v31005/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove634 v37905/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove678;v28454/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove208 v37053/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove237 v29745/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove271 v37126/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove293 v3\
    1385/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve322 v38821/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove342 v33571/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove383 v39329/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove429 v29106/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove466 v37305/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove495 v29852/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove520 v37432/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove542 v31742/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove572 v39016/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove600 v33727/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove638 v39680/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove682;\
    v28469/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move208 v37054/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove237 v29730/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove271 v37120/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove293 v31401/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove322 v38822/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove343 v33553/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v39308/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v29128/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove466 v37287/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove495 v29843/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove520 v37421\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove54\
    2 v31763/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove572 v38995/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove600 v33709/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove638 v39659/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0005.maskMove682"

/-- Consecutive entries of Row011From000Witnesses, part 2. -/
noncomputable def Row011From000WitnessesChunk2 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v28474/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove208 v37044/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove237 v29749/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove271 v37122/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove292 v31402/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove322 v38828/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove342 v33580/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v393\
    41/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    429 v29133/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove466 v37312/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove495 v29855/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove519 v37438/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove543 v31764/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove572 v39028/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove600 v33736/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove638 v39692/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove682;v28460/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove208 v37039/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove237 v29706/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove271 v3\
    7106/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve293 v31400/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove322 v38815/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove343 v33536/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove383 v39299/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove429 v29119/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove466 v37279/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove495 v29828/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove519 v37415/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove542 v31762/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove572 v38986/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove600 v33692/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove638 \
    v39650/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.mask\
    Move682;v28439/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove208 v37048/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove239 v29741/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove271 v37124/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove293 v31379/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove322 v38805/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove342 v33560/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v39316/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v29089/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove466 v37294/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove495 v29848\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove52\
    0 v37428/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove543 v31735/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove572 v39003/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove600 v33716/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove638 v39667/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0005.maskMove682"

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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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

end EN.Certificate.ReplayGluingRows.Block076.Rows008From000
end
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block076 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block076



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block076.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block076.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The serialized patterns and relabeling witnesses for the flag-pair cells. -/
def gluingRows : Array (Array (List PatternKey × List (ℕ × ReplayPermutation))) := #[
  EN.Certificate.ReplayGluingRows.Block076.Rows000From000.Row000From000,
  EN.Certificate.ReplayGluingRows.Block076.Rows000From000.Row001From000,
  EN.Certificate.ReplayGluingRows.Block076.Rows000From000.Row002From000,
  EN.Certificate.ReplayGluingRows.Block076.Rows000From000.Row003From000,
  EN.Certificate.ReplayGluingRows.Block076.Rows000From000.Row004From000,
  EN.Certificate.ReplayGluingRows.Block076.Rows000From000.Row005From000,
  EN.Certificate.ReplayGluingRows.Block076.Rows000From000.Row006From000,
  EN.Certificate.ReplayGluingRows.Block076.Rows000From000.Row007From000,
  EN.Certificate.ReplayGluingRows.Block076.Rows008From000.Row008From000,
  EN.Certificate.ReplayGluingRows.Block076.Rows008From000.Row009From000,
  EN.Certificate.ReplayGluingRows.Block076.Rows008From000.Row010From000,
  EN.Certificate.ReplayGluingRows.Block076.Rows008From000.Row011From000,
  EN.Certificate.ReplayGluingRows.Block076.Rows008From000.Row012From000,
  EN.Certificate.ReplayGluingRows.Block076.Rows008From000.Row013From000,
  EN.Certificate.ReplayGluingRows.Block076.Rows008From000.Row014From000,
  EN.Certificate.ReplayGluingRows.Block076.Rows008From000.Row015From000,
  EN.Certificate.ReplayGluingRows.Block076.Rows016From000.Row016From000,
  EN.Certificate.ReplayGluingRows.Block076.Rows016From000.Row017From000,
  EN.Certificate.ReplayGluingRows.Block076.Rows016From000.Row018From000,
  EN.Certificate.ReplayGluingRows.Block076.Rows016From000.Row019From000,
  EN.Certificate.ReplayGluingRows.Block076.Rows016From000.Row020From000,
  EN.Certificate.ReplayGluingRows.Block076.Rows016From000.Row021From000,
  EN.Certificate.ReplayGluingRows.Block076.Rows016From000.Row022From000,
  EN.Certificate.ReplayGluingRows.Block076.Rows016From000.Row023From000,
  EN.Certificate.ReplayGluingRows.Block076.Rows024From000.Row024From000,
  EN.Certificate.ReplayGluingRows.Block076.Rows024From000.Row025From000,
  EN.Certificate.ReplayGluingRows.Block076.Rows024From000.Row026From000,
  EN.Certificate.ReplayGluingRows.Block076.Rows024From000.Row027From000,
  EN.Certificate.ReplayGluingRows.Block076.Rows024From000.Row028From000,
  EN.Certificate.ReplayGluingRows.Block076.Rows024From000.Row029From000,
  EN.Certificate.ReplayGluingRows.Block076.Rows024From000.Row030From000,
  EN.Certificate.ReplayGluingRows.Block076.Rows024From000.Row031From000,
  EN.Certificate.ReplayGluingRows.Block076.Rows032From000.Row032From000,
  EN.Certificate.ReplayGluingRows.Block076.Rows032From000.Row033From000
]

/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
  (((gluingRows[i.val]?.getD #[])[j.val]?.getD ([], [])).1)

theorem cellsOK (i j : Fin block.flags.size) (hupper : i ≤ j) :
    ∃ F G, decodeFlag root block.flags[i.val] = some F ∧
      decodeFlag root block.flags[j.val] = some G ∧
      RootedFlag.replayGluing F G = some (keys i j) := by
  fin_cases i
  · exact EN.Certificate.ReplayGluingRows.Block076.Rows000From000.Row000From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block076.Rows000From000.Row001From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block076.Rows000From000.Row002From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block076.Rows000From000.Row003From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block076.Rows000From000.Row004From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block076.Rows000From000.Row005From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block076.Rows000From000.Row006From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block076.Rows000From000.Row007From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block076.Rows008From000.Row008From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block076.Rows008From000.Row009From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block076.Rows008From000.Row010From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block076.Rows008From000.Row011From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block076.Rows008From000.Row012From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block076.Rows008From000.Row013From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block076.Rows008From000.Row014From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block076.Rows008From000.Row015From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block076.Rows016From000.Row016From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block076.Rows016From000.Row017From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block076.Rows016From000.Row018From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block076.Rows016From000.Row019From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block076.Rows016From000.Row020From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block076.Rows016From000.Row021From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block076.Rows016From000.Row022From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block076.Rows016From000.Row023From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block076.Rows024From000.Row024From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block076.Rows024From000.Row025From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block076.Rows024From000.Row026From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block076.Rows024From000.Row027From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block076.Rows024From000.Row028From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block076.Rows024From000.Row029From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block076.Rows024From000.Row030From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block076.Rows024From000.Row031From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block076.Rows032From000.Row032From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block076.Rows032From000.Row033From000OK j hupper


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
    EN.Certificate.ReplaySquareRows.Block076.matrixQ (reflectUpperKeys keys)

theorem table_nonneg {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate table (fun K => tK K H w D) :=
  replayBlock_nonneg_upper H w D block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block076.matrixQ_eq
    (fun i j hij _ => keys_eq i j hij) weightsOK hD hmax hw

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := replayBlockTerms EN.Certificate.ReplaySquareRows.Block076.matrixQ
    (reflectUpperKeys keys)

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ block.flags.size) : ReplayTerms :=
  replayBlockTermsSlice EN.Certificate.ReplaySquareRows.Block076.matrixQ (reflectUpperKeys keys)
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


end EN.Certificate.ReplayVerifiedBlock.Block076
end
end
