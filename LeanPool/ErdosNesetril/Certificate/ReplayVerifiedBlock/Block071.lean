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
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P066
public import LeanPool.ErdosNesetril.Replay.Keys.P067
public import LeanPool.ErdosNesetril.Replay.Keys.P071
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block059Matrix
public import LeanPool.ErdosNesetril.Replay.Batches.GluingBlock071.B0001

/-! Check gluing witnesses and assemble the verified table for block 071. -/

@[expose] public section

/- ENReplay.Batches.GluingBlock071.B0002 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block071.Rows024From000

open EN.Certificate.ReplayGluingRows.Block071
    EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 024 starting at column 000. -/
noncomputable def Row024From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;v17666 v23494 v19046 v32144 v19046 v32144 v21099 v33324 v17785 v32046 \
    v19543 v32184 v19543 v32184 v21123 v33362;v17660 v23495 v19037 v32150 v19028 v32145 v21098 v33\
    326 v17776 v32047 v19528 v32197 v19518 v32185 v21126 v33364;v18943 v23529 v27472 v32336 v2598\
    8 v32223 v31396 v39172 v22684 v38142 v28350 v38483 v26724 v38174 v31459 v39250;v18959 v23529 v\
    27493 v32336 v26018 v32214 v31405 v39170 v22704 v38142 v28365 v38483 v26766 v38167 v31462 v392\
    48;v18957 v23536 v27480 v32344 v26014 v32238 v31380 v39128 v22701 v38140 v28329 v38459 v26764 \
    v38171 v31423 v39206;v18961 v23540 v27505 v32355 v26023 v32245 v31389 v39147 v22708 v38144 v28\
    337 v38472 v26765 v38172 v31440 v39225;v18948 v23541 v27502 v32362 v25996 v32246 v31401 v3916\
    9 v22690 v38136 v28355 v38482 v26733 v38154 v31460 v39247;v05433 v09563 v06280 v09727;v16899 v\
    22155 v24860 v28447 v18441 v25750 v28451 v37042 v18615 v28261 v27293 v37210 v19516 v28318 v291\
    03 v37275;v05476 v09569 v06378 v09701"

/-- The serialization and relabeling witnesses for row 024 from column 000. -/
noncomputable def Row024From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;v17666/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove198 v23494/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove217 v19046/EN.Certificate.ReplayGluingRows.Block071.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove237 v32144/EN.Certificate.ReplayGluingRows.Block07\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v19046/EN.Certificate.ReplayGluingRows\
    .Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove266 v32144/EN.Certificate.ReplayGl\
    uingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 v21099/EN.Certificate.\
    ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove292 v33324/EN.Cert\
    ificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove312 v17785\
    /EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove32\
    7 v32046/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove345 v19543/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove370 v32184/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove386 v19543/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove404 v32184/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove415 v21123/EN.Certificate.ReplayGluingRows.Block071.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove430 v33362/EN.Certificate.ReplayGluingRows.Block\
    071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove445;v17660/EN.Certificate.ReplayGluingRo\
    ws.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove200 v23495/EN.Certificate.Replay\
    GluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove219 v19037/EN.Certificat\
    e.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove237 v32150/EN.Ce\
    rtificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v190\
    28/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    266 v32145/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove278 v21098/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove292 v33326/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove312 v17776/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove329 v32047/EN.Certificate.ReplayGluingRows.Block071.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove347 v19528/EN.Certificate.ReplayGluingRows.Block071.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove370 v32197/EN.Certificate.ReplayGluingRows.Blo\
    ck071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove386 v19518/EN.Certificate.ReplayGluing\
    Rows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove404 v32185/EN.Certificate.Repl\
    ayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove415 v21126/EN.Certific\
    ate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove430 v33364/EN.\
    Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove445;v1\
    8943/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve201 v23529/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove220 v27472/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove238 v32336/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove254 v25988/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove267 v32223/EN.Certificate.ReplayGluingRows.Block071.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove279 v31396/EN.Certificate.ReplayGluingRows.Block071.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 v39172/EN.Certificate.ReplayGluingRows.B\
    lock071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v22684/EN.Certificate.ReplayGlui\
    ngRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove330 v38142/EN.Certificate.Re\
    playGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove348 v28350/EN.Certif\
    icate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove371 v38483/E\
    N.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove387 \
    v26724/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move405 v38174/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove417 v31459/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove432 v39250/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove447;v18959/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove201 v23529/EN.Certificate.ReplayGluingRows.Block071.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove222 v27493/EN.Certificate.ReplayGluingRows.Block07\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove238 v32336/EN.Certificate.ReplayGluingRows\
    .Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v26018/EN.Certificate.ReplayGl\
    uingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v32214/EN.Certificate.\
    ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove279 v31405/EN.Cert\
    ificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove296 v39170\
    /EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove31\
    4 v22704/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove330 v38142/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove350 v28365/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove371 v38483/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove388 v26766/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove405 v38167/EN.Certificate.ReplayGluingRows.Block071.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove416 v31462/EN.Certificate.ReplayGluingRows.Block\
    071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove432 v39248/EN.Certificate.ReplayGluingRo\
    ws.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove447;v18957/EN.Certificate.Replay\
    GluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove202 v23536/EN.Certificat\
    e.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove221 v27480/EN.Ce\
    rtificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove238 v323\
    44/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    254 v26014/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove267 v32238/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove279 v31380/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove296 v39128/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove314 v22701/EN.Certificate.ReplayGluingRows.Block071.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove331 v38140/EN.Certificate.ReplayGluingRows.Block071.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove352 v28329/EN.Certificate.ReplayGluingRows.Blo\
    ck071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove371 v38459/EN.Certificate.ReplayGluing\
    Rows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove387 v26764/EN.Certificate.Repl\
    ayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove405 v38171/EN.Certific\
    ate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove417 v31423/EN.\
    Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove432 v3\
    9206/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve447;v18961/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove201 v23540/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove220 v27505/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove238 v32355/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove254 v26023/EN.Certificate.ReplayGluingRows.Block071.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v32245/EN.Certificate.ReplayGluingRows.Block071.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove279 v31389/EN.Certificate.ReplayGluingRows.B\
    lock071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 v39147/EN.Certificate.ReplayGlui\
    ngRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v22708/EN.Certificate.Re\
    playGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove330 v38144/EN.Certif\
    icate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove351 v28337/E\
    N.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove371 \
    v38472/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move387 v26765/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove405 v38172/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove417 v31440/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove432 v39225/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove447;v18948/EN.Certificate.ReplayGluingRows.Block071.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove201 v23541/EN.Certificate.ReplayGluingRows.Block07\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove220 v27502/EN.Certificate.ReplayGluingRows\
    .Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove238 v32362/EN.Certificate.ReplayGl\
    uingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v25996/EN.Certificate.\
    ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v32246/EN.Cert\
    ificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove279 v31401\
    /EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove29\
    5 v39169/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove314 v22690/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove330 v38136/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove348 v28355/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove371 v38482/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove387 v26733/EN.Certificate.ReplayGluingRows.Block071.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove405 v38154/EN.Certificate.ReplayGluingRows.Block\
    071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove416 v31460/EN.Certificate.ReplayGluingRo\
    ws.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove432 v39247/EN.Certificate.Replay\
    GluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove447;v05433/EN.Certificat\
    e.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove81 v09563/EN.Cer\
    tificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove139 v0628\
    0/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove1\
    73 v09727/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove188;v16899/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0001.maskMove207 v22155/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0001.maskMove231 v24860/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0001.maskMove241 v28447/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0002.maskMove259 v18441/EN.Certificate.ReplayGluingRows.Block071.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 v25750/EN.Certificate.ReplayGluingRows.Bloc\
    k071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove283 v28451/EN.Certificate.ReplayGluingR\
    ows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove300 v37042/EN.Certificate.Repla\
    yGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove319 v18615/EN.Certifica\
    te.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove336 v28261/EN.C\
    ertificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove361 v27\
    293/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMov\
    e375 v37210/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003\
    .maskMove393 v19516/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0003.maskMove409 v28318/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0003.maskMove421 v29103/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0003.maskMove438 v37275/EN.Certificate.ReplayGluingRows.Block071.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0003.maskMove452;v05476/EN.Certificate.ReplayGluingRows.Block071.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove81 v09569/EN.Certificate.ReplayGluingRows.Blo\
    ck071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove138 v06378/EN.Certificate.ReplayGluing\
    Rows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove173 v09701/EN.Certificate.Repl\
    ayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove188"

/-- The block column at an offset from column 000 in row 024. -/
noncomputable def Row024From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 024 from column 000. -/
abbrev Row024From000Claim (j : Fin 34) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 24) (Row024From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row024From000Witnesses[j.val]?.getD []) (Row024From000[j.val]?.getD ([], [])).1 = true

theorem Row024From000Slice0Cell0 : Row024From000Claim (indexAfter (n := 34) 24 (indexFromSlice
    (0 : Fin ((10 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 34) 24 (indexFromSlice (0 : Fin ((10 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template46
      (Row024From000Witnesses[(indexAfter (n := 34) 24 (indexFromSlice (0 : Fin ((10 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 34) 24 (indexFromSlice (0 : Fin ((10 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice0Cell1 : Row024From000Claim (indexAfter (n := 34) 24 (indexFromSlice
    (0 : Fin ((10 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 34) 24 (indexFromSlice (0 : Fin ((10 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template46
      (Row024From000Witnesses[(indexAfter (n := 34) 24 (indexFromSlice (0 : Fin ((10 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 34) 24 (indexFromSlice (0 : Fin ((10 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice0Cell2 : Row024From000Claim (indexAfter (n := 34) 24 (indexFromSlice
    (0 : Fin ((10 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 34) 24 (indexFromSlice (0 : Fin ((10 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template48
      (Row024From000Witnesses[(indexAfter (n := 34) 24 (indexFromSlice (0 : Fin ((10 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 34) 24 (indexFromSlice (0 : Fin ((10 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice0Cell3 : Row024From000Claim (indexAfter (n := 34) 24 (indexFromSlice
    (0 : Fin ((10 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 34) 24 (indexFromSlice (0 : Fin ((10 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template48
      (Row024From000Witnesses[(indexAfter (n := 34) 24 (indexFromSlice (0 : Fin ((10 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 34) 24 (indexFromSlice (0 : Fin ((10 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice0Cell4 : Row024From000Claim (indexAfter (n := 34) 24 (indexFromSlice
    (0 : Fin ((10 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 34) 24 (indexFromSlice (0 : Fin ((10 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template48
      (Row024From000Witnesses[(indexAfter (n := 34) 24 (indexFromSlice (0 : Fin ((10 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 34) 24 (indexFromSlice (0 : Fin ((10 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice0Cell5 : Row024From000Claim (indexAfter (n := 34) 24 (indexFromSlice
    (0 : Fin ((10 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 34) 24 (indexFromSlice (0 : Fin ((10 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template48
      (Row024From000Witnesses[(indexAfter (n := 34) 24 (indexFromSlice (0 : Fin ((10 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 34) 24 (indexFromSlice (0 : Fin ((10 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice0Cell6 : Row024From000Claim (indexAfter (n := 34) 24 (indexFromSlice
    (0 : Fin ((10 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 34) 24 (indexFromSlice (0 : Fin ((10 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template48
      (Row024From000Witnesses[(indexAfter (n := 34) 24 (indexFromSlice (0 : Fin ((10 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 34) 24 (indexFromSlice (0 : Fin ((10 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice0Cell7 : Row024From000Claim (indexAfter (n := 34) 24 (indexFromSlice
    (0 : Fin ((10 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 34) 24 (indexFromSlice (0 : Fin ((10 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template49
      (Row024From000Witnesses[(indexAfter (n := 34) 24 (indexFromSlice (0 : Fin ((10 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 34) 24 (indexFromSlice (0 : Fin ((10 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice0Cell8 : Row024From000Claim (indexAfter (n := 34) 24 (indexFromSlice
    (0 : Fin ((10 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 34) 24 (indexFromSlice (0 : Fin ((10 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template50
      (Row024From000Witnesses[(indexAfter (n := 34) 24 (indexFromSlice (0 : Fin ((10 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 34) 24 (indexFromSlice (0 : Fin ((10 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice0Cell9 : Row024From000Claim (indexAfter (n := 34) 24 (indexFromSlice
    (0 : Fin ((10 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 34) 24 (indexFromSlice (0 : Fin ((10 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template49
      (Row024From000Witnesses[(indexAfter (n := 34) 24 (indexFromSlice (0 : Fin ((10 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 34) 24 (indexFromSlice (0 : Fin ((10 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice0 : ∀ j : Fin (indexSliceWidth 10 (0 : Fin ((10 + 15) / 16))),
    Row024From000Claim (indexAfter (n := 34) 24 (indexFromSlice (0 : Fin ((10 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row024From000Slice0Cell0
  · exact Row024From000Slice0Cell1
  · exact Row024From000Slice0Cell2
  · exact Row024From000Slice0Cell3
  · exact Row024From000Slice0Cell4
  · exact Row024From000Slice0Cell5
  · exact Row024From000Slice0Cell6
  · exact Row024From000Slice0Cell7
  · exact Row024From000Slice0Cell8
  · exact Row024From000Slice0Cell9

theorem Row024From000Tail : ∀ j : Fin 10, Row024From000Claim (indexAfter (n := 34) 24 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row024From000Slice0

theorem Row024From000Check : ∀ j : Fin 34, 24 ≤ j.val + 0 → Row024From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 24) Row024From000Tail j hupper


theorem Row024From000OK (j : Fin 34) (hupper : 24 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 24).val] = some F ∧
      decodeFlag root block.flags[(Row024From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row024From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row024From000Check j hupper)



/-- The pattern keys and flag relabelings for row 025 starting at column 000. -/
noncomputable def Row025From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;v17658 v23498 v19026 v32152 v19026 v32152 v21096 v33330 v17773 v3205\
    1 v19515 v32201 v19515 v32201 v21130 v33368;v18940 v23531 v27469 v32337 v25984 v32228 v31393 v\
    39187 v22680 v38138 v28348 v38489 v26720 v38177 v31465 v39265;v18951 v23532 v27490 v32338 v260\
    02 v32219 v31405 v39182 v22693 v38140 v28360 v38491 v26744 v38165 v31471 v39260;v18950 v23538 \
    v27477 v32345 v26001 v32243 v31380 v39133 v22692 v38142 v28327 v38462 v26742 v38179 v31426 v39\
    211;v18952 v23542 v27497 v32356 v26005 v32254 v31386 v39152 v22695 v38145 v28335 v38475 v2674\
    3 v38181 v31443 v39230;v18945 v23544 v27496 v32366 v25992 v32258 v31399 v39178 v22686 v38133 v\
    28353 v38487 v26729 v38151 v31468 v39256;v05426 v09544 v06266 v09715;v16898 v22169 v24857 v284\
    60 v18440 v25769 v28443 v37039 v18614 v28266 v27291 v37207 v19515 v28353 v29093 v37296;v05464 \
    v09555 v06329 v09687"

/-- The serialization and relabeling witnesses for row 025 from column 000. -/
noncomputable def Row025From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;v17658/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove198 v23498/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove217 v19026/EN.Certificate.ReplayGluingRows.Block071.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove237 v32152/EN.Certificate.ReplayGluingRows.Block0\
    71.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v19026/EN.Certificate.ReplayGluingRow\
    s.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove266 v32152/EN.Certificate.ReplayG\
    luingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 v21096/EN.Certificate\
    .ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove290 v33330/EN.Cer\
    tificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove312 v1777\
    3/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove3\
    27 v32051/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.m\
    askMove345 v19515/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0002.maskMove370 v32201/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0003.maskMove386 v19515/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0003.maskMove404 v32201/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0003.maskMove415 v21130/EN.Certificate.ReplayGluingRows.Block071.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0003.maskMove430 v33368/EN.Certificate.ReplayGluingRows.Bloc\
    k071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove445;v18940/EN.Certificate.ReplayGluingR\
    ows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove201 v23531/EN.Certificate.Repla\
    yGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove220 v27469/EN.Certifica\
    te.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove238 v32337/EN.C\
    ertificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v25\
    984/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMov\
    e267 v32228/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002\
    .maskMove279 v31393/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0002.maskMove295 v39187/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0002.maskMove314 v22680/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0002.maskMove330 v38138/EN.Certificate.ReplayGluingRows.Block071.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0002.maskMove348 v28348/EN.Certificate.ReplayGluingRows.Block071.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove371 v38489/EN.Certificate.ReplayGluingRows.Bl\
    ock071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove387 v26720/EN.Certificate.ReplayGluin\
    gRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove405 v38177/EN.Certificate.Rep\
    layGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove416 v31465/EN.Certifi\
    cate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove432 v39265/EN\
    .Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove447;v\
    18951/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
    ove201 v23532/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove222 v27490/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0001.maskMove238 v32338/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0001.maskMove255 v26002/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0002.maskMove267 v32219/EN.Certificate.ReplayGluingRows.Block071.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0002.maskMove279 v31405/EN.Certificate.ReplayGluingRows.Block071\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 v39182/EN.Certificate.ReplayGluingRows.\
    Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v22693/EN.Certificate.ReplayGlu\
    ingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove330 v38140/EN.Certificate.R\
    eplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove350 v28360/EN.Certi\
    ficate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove371 v38491/\
    EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove38\
    8 v26744/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove405 v38165/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove416 v31471/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove432 v39260/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove447;v18950/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove202 v23538/EN.Certificate.ReplayGluingRows.Block071.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove221 v27477/EN.Certificate.ReplayGluingRows.Block\
    071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove238 v32345/EN.Certificate.ReplayGluingRo\
    ws.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v26001/EN.Certificate.Replay\
    GluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v32243/EN.Certificat\
    e.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove279 v31380/EN.Ce\
    rtificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 v391\
    33/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    314 v22692/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove331 v38142/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove352 v28327/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove371 v38462/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove387 v26742/EN.Certificate.ReplayGluingRows.Block071.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove405 v38179/EN.Certificate.ReplayGluingRows.Block071.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove417 v31426/EN.Certificate.ReplayGluingRows.Blo\
    ck071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove432 v39211/EN.Certificate.ReplayGluing\
    Rows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove447;v18952/EN.Certificate.Repl\
    ayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove202 v23542/EN.Certific\
    ate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove221 v27497/EN.\
    Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove238 v3\
    2356/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve254 v26005/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove267 v32254/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove279 v31386/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove295 v39152/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove314 v22695/EN.Certificate.ReplayGluingRows.Block071.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove331 v38145/EN.Certificate.ReplayGluingRows.Block071.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove349 v28335/EN.Certificate.ReplayGluingRows.B\
    lock071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove371 v38475/EN.Certificate.ReplayGlui\
    ngRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove387 v26743/EN.Certificate.Re\
    playGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove405 v38181/EN.Certif\
    icate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove416 v31443/E\
    N.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove432 \
    v39230/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move447;v18945/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove201 v23544/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove220 v27496/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove238 v32366/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove254 v25992/EN.Certificate.ReplayGluingRows.Block071.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v32258/EN.Certificate.ReplayGluingRows.Block07\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove279 v31399/EN.Certificate.ReplayGluingRows\
    .Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 v39178/EN.Certificate.ReplayGl\
    uingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v22686/EN.Certificate.\
    ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove330 v38133/EN.Cert\
    ificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove348 v28353\
    /EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove37\
    1 v38487/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove387 v26729/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove405 v38151/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove416 v31468/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove432 v39256/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove447;v05426/EN.Certificate.ReplayGluingRows.Block071.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove81 v09544/EN.Certificate.ReplayGluingRows.Block0\
    71.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove139 v06266/EN.Certificate.ReplayGluingRow\
    s.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove173 v09715/EN.Certificate.ReplayG\
    luingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove188;v16898/EN.Certificate\
    .ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove207 v22169/EN.Cer\
    tificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove231 v2485\
    7/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove2\
    42 v28460/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.m\
    askMove259 v18440/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0002.maskMove270 v25769/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0002.maskMove283 v28443/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0002.maskMove300 v37039/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0002.maskMove318 v18614/EN.Certificate.ReplayGluingRows.Block071.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0002.maskMove336 v28266/EN.Certificate.ReplayGluingRows.Bloc\
    k071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove362 v27291/EN.Certificate.ReplayGluingR\
    ows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove377 v37207/EN.Certificate.Repla\
    yGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove392 v19515/EN.Certifica\
    te.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove409 v28353/EN.C\
    ertificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove421 v29\
    093/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMov\
    e438 v37296/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003\
    .maskMove452;v05464/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove81 v09555/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove138 v06329/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove173 v09687/EN.Certificate.ReplayGluingRows.Block071.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove188"

/-- The block column at an offset from column 000 in row 025. -/
noncomputable def Row025From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 025 from column 000. -/
abbrev Row025From000Claim (j : Fin 34) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 25) (Row025From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row025From000Witnesses[j.val]?.getD []) (Row025From000[j.val]?.getD ([], [])).1 = true

theorem Row025From000Slice0Cell0 : Row025From000Claim (indexAfter (n := 34) 25 (indexFromSlice
    (0 : Fin ((9 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 34) 25 (indexFromSlice (0 : Fin ((9 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template46
      (Row025From000Witnesses[(indexAfter (n := 34) 25 (indexFromSlice (0 : Fin ((9 + 15) / 16))
        ⟨0, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 34) 25 (indexFromSlice (0 : Fin ((9 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice0Cell1 : Row025From000Claim (indexAfter (n := 34) 25 (indexFromSlice
    (0 : Fin ((9 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 34) 25 (indexFromSlice (0 : Fin ((9 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template48
      (Row025From000Witnesses[(indexAfter (n := 34) 25 (indexFromSlice (0 : Fin ((9 + 15) / 16))
        ⟨1, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 34) 25 (indexFromSlice (0 : Fin ((9 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice0Cell2 : Row025From000Claim (indexAfter (n := 34) 25 (indexFromSlice
    (0 : Fin ((9 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 34) 25 (indexFromSlice (0 : Fin ((9 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template48
      (Row025From000Witnesses[(indexAfter (n := 34) 25 (indexFromSlice (0 : Fin ((9 + 15) / 16))
        ⟨2, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 34) 25 (indexFromSlice (0 : Fin ((9 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice0Cell3 : Row025From000Claim (indexAfter (n := 34) 25 (indexFromSlice
    (0 : Fin ((9 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 34) 25 (indexFromSlice (0 : Fin ((9 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template48
      (Row025From000Witnesses[(indexAfter (n := 34) 25 (indexFromSlice (0 : Fin ((9 + 15) / 16))
        ⟨3, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 34) 25 (indexFromSlice (0 : Fin ((9 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice0Cell4 : Row025From000Claim (indexAfter (n := 34) 25 (indexFromSlice
    (0 : Fin ((9 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 34) 25 (indexFromSlice (0 : Fin ((9 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template48
      (Row025From000Witnesses[(indexAfter (n := 34) 25 (indexFromSlice (0 : Fin ((9 + 15) / 16))
        ⟨4, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 34) 25 (indexFromSlice (0 : Fin ((9 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice0Cell5 : Row025From000Claim (indexAfter (n := 34) 25 (indexFromSlice
    (0 : Fin ((9 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 34) 25 (indexFromSlice (0 : Fin ((9 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template48
      (Row025From000Witnesses[(indexAfter (n := 34) 25 (indexFromSlice (0 : Fin ((9 + 15) / 16))
        ⟨5, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 34) 25 (indexFromSlice (0 : Fin ((9 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice0Cell6 : Row025From000Claim (indexAfter (n := 34) 25 (indexFromSlice
    (0 : Fin ((9 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 34) 25 (indexFromSlice (0 : Fin ((9 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template49
      (Row025From000Witnesses[(indexAfter (n := 34) 25 (indexFromSlice (0 : Fin ((9 + 15) / 16))
        ⟨6, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 34) 25 (indexFromSlice (0 : Fin ((9 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice0Cell7 : Row025From000Claim (indexAfter (n := 34) 25 (indexFromSlice
    (0 : Fin ((9 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 34) 25 (indexFromSlice (0 : Fin ((9 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template50
      (Row025From000Witnesses[(indexAfter (n := 34) 25 (indexFromSlice (0 : Fin ((9 + 15) / 16))
        ⟨7, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 34) 25 (indexFromSlice (0 : Fin ((9 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice0Cell8 : Row025From000Claim (indexAfter (n := 34) 25 (indexFromSlice
    (0 : Fin ((9 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 34) 25 (indexFromSlice (0 : Fin ((9 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template49
      (Row025From000Witnesses[(indexAfter (n := 34) 25 (indexFromSlice (0 : Fin ((9 + 15) / 16))
        ⟨8, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 34) 25 (indexFromSlice (0 : Fin ((9 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice0 : ∀ j : Fin (indexSliceWidth 9 (0 : Fin ((9 + 15) / 16))),
    Row025From000Claim (indexAfter (n := 34) 25 (indexFromSlice (0 : Fin ((9 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row025From000Slice0Cell0
  · exact Row025From000Slice0Cell1
  · exact Row025From000Slice0Cell2
  · exact Row025From000Slice0Cell3
  · exact Row025From000Slice0Cell4
  · exact Row025From000Slice0Cell5
  · exact Row025From000Slice0Cell6
  · exact Row025From000Slice0Cell7
  · exact Row025From000Slice0Cell8

theorem Row025From000Tail : ∀ j : Fin 9, Row025From000Claim (indexAfter (n := 34) 25 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row025From000Slice0

theorem Row025From000Check : ∀ j : Fin 34, 25 ≤ j.val + 0 → Row025From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 25) Row025From000Tail j hupper


theorem Row025From000OK (j : Fin 34) (hupper : 25 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 25).val] = some F ∧
      decodeFlag root block.flags[(Row025From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row025From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row025From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block071.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block071.Rows024From000

open EN.Certificate.ReplayGluingRows.Block071
    EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 026 starting at column 000. -/
noncomputable def Row026From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v19904 v23574 v27635 v32427 v27635 v32427 v38823 v40933 v23547 v4382\
    8 v32265 v43912 v32265 v43912 v38866 v44222;v19906 v23575 v27639 v32428 v27637 v32419 v38824 v\
    40915 v23549 v43829 v32269 v43913 v32268 v43909 v38867 v44218;v19905 v23576 v27636 v32429 v276\
    38 v32430 v38802 v40925 v23548 v43822 v32266 v43879 v32267 v43900 v38845 v44194;v19908 v23577 \
    v27642 v32431 v27643 v32432 v38818 v40937 v23552 v43826 v32273 v43894 v32275 v43905 v38861 v44\
    212;v19907 v23578 v27641 v32436 v27640 v32433 v38825 v40936 v23550 v43830 v32271 v43916 v3227\
    0 v43914 v38868 v44224;v09511 v12751 v12518 v13005;v18624 v22903 v27296 v29131 v25852 v30449 v\
    37220 v37315 v28256 v38252 v37205 v40990 v32200 v38492 v40986 v41586;v09531 v12771 v12540 v129\
    48"

/-- The serialization and relabeling witnesses for row 026 from column 000. -/
noncomputable def Row026From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v19904/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove203 v23574/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove223 v27635/EN.Certificate.ReplayGluingRows.Block071.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove239 v32427/EN.Certificate.ReplayGluingRows.Block\
    071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 v27635/EN.Certificate.ReplayGluingRo\
    ws.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v32427/EN.Certificate.Replay\
    GluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v38823/EN.Certificat\
    e.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove297 v40933/EN.Ce\
    rtificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove316 v235\
    47/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    332 v43828/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove353 v32265/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove372 v43912/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove389 v32265/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove406 v43912/EN.Certificate.ReplayGluingRows.Block071.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove418 v38866/EN.Certificate.ReplayGluingRows.Block071.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove433 v44222/EN.Certificate.ReplayGluingRows.Blo\
    ck071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove448;v19906/EN.Certificate.ReplayGluing\
    Rows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove205 v23575/EN.Certificate.Repl\
    ayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove225 v27639/EN.Certific\
    ate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove239 v32428/EN.\
    Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 v2\
    7637/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve268 v32419/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove280 v38824/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove298 v40915/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove316 v23549/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove334 v43829/EN.Certificate.ReplayGluingRows.Block071.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove355 v32269/EN.Certificate.ReplayGluingRows.Block071.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove372 v43913/EN.Certificate.ReplayGluingRows.B\
    lock071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v32268/EN.Certificate.ReplayGlui\
    ngRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove406 v43909/EN.Certificate.Re\
    playGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove418 v38867/EN.Certif\
    icate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove434 v44218/E\
    N.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove449;\
    v19905/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move204 v23576/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove224 v27636/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove239 v32429/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove256 v27638/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove268 v32430/EN.Certificate.ReplayGluingRows.Block071.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v38802/EN.Certificate.ReplayGluingRows.Block07\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove298 v40925/EN.Certificate.ReplayGluingRows\
    .Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove316 v23548/EN.Certificate.ReplayGl\
    uingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove333 v43822/EN.Certificate.\
    ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove354 v32266/EN.Cert\
    ificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove372 v43879\
    /EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove38\
    9 v32267/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove406 v43900/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove418 v38845/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove434 v44194/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove449;v19908/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove204 v23577/EN.Certificate.ReplayGluingRows.Block071.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove224 v27642/EN.Certificate.ReplayGluingRows.Block\
    071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove239 v32431/EN.Certificate.ReplayGluingRo\
    ws.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 v27643/EN.Certificate.Replay\
    GluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v32432/EN.Certificat\
    e.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v38818/EN.Ce\
    rtificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove298 v409\
    37/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    316 v23552/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove333 v43826/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove354 v32273/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove372 v43894/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove389 v32275/EN.Certificate.ReplayGluingRows.Block071.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove406 v43905/EN.Certificate.ReplayGluingRows.Block071.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove418 v38861/EN.Certificate.ReplayGluingRows.Blo\
    ck071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove434 v44212/EN.Certificate.ReplayGluing\
    Rows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove449;v19907/EN.Certificate.Repl\
    ayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove205 v23578/EN.Certific\
    ate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove225 v27641/EN.\
    Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove239 v3\
    2436/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve256 v27640/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove268 v32433/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove280 v38825/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove298 v40936/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove316 v23550/EN.Certificate.ReplayGluingRows.Block071.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove334 v43830/EN.Certificate.ReplayGluingRows.Block071.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove355 v32271/EN.Certificate.ReplayGluingRows.B\
    lock071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove372 v43916/EN.Certificate.ReplayGlui\
    ngRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v32270/EN.Certificate.Re\
    playGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove406 v43914/EN.Certif\
    icate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove418 v38868/E\
    N.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove434 \
    v44224/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move449;v09511/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    000.maskMove83 v12751/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0001.maskMove140 v12518/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0001.maskMove175 v13005/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove190;v18624/EN.Certificate.ReplayGluingRows.Block071.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove208 v22903/EN.Certificate.ReplayGluingRows.Block071\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove232 v27296/EN.Certificate.ReplayGluingRows.\
    Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v29131/EN.Certificate.ReplayGlu\
    ingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove260 v25852/EN.Certificate.R\
    eplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v30449/EN.Certi\
    ficate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove284 v37220/\
    EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove30\
    3 v37315/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove320 v28256/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove337 v38252/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove363 v37205/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove378 v40990/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove394 v32200/EN.Certificate.ReplayGluingRows.Block071.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove410 v38492/EN.Certificate.ReplayGluingRows.Block\
    071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove422 v40986/EN.Certificate.ReplayGluingRo\
    ws.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove439 v41586/EN.Certificate.Replay\
    GluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove454;v09531/EN.Certificat\
    e.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove83 v12771/EN.Cer\
    tificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove140 v1254\
    0/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove1\
    74 v12948/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove190"

/-- The block column at an offset from column 000 in row 026. -/
noncomputable def Row026From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 026 from column 000. -/
abbrev Row026From000Claim (j : Fin 34) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 26) (Row026From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row026From000Witnesses[j.val]?.getD []) (Row026From000[j.val]?.getD ([], [])).1 = true

theorem Row026From000Slice0Cell0 : Row026From000Claim (indexAfter (n := 34) 26 (indexFromSlice
    (0 : Fin ((8 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 34) 26 (indexFromSlice (0 : Fin ((8 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template51
      (Row026From000Witnesses[(indexAfter (n := 34) 26 (indexFromSlice (0 : Fin ((8 + 15) / 16))
        ⟨0, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 34) 26 (indexFromSlice (0 : Fin ((8 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice0Cell1 : Row026From000Claim (indexAfter (n := 34) 26 (indexFromSlice
    (0 : Fin ((8 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 34) 26 (indexFromSlice (0 : Fin ((8 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template51
      (Row026From000Witnesses[(indexAfter (n := 34) 26 (indexFromSlice (0 : Fin ((8 + 15) / 16))
        ⟨1, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 34) 26 (indexFromSlice (0 : Fin ((8 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice0Cell2 : Row026From000Claim (indexAfter (n := 34) 26 (indexFromSlice
    (0 : Fin ((8 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 34) 26 (indexFromSlice (0 : Fin ((8 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template51
      (Row026From000Witnesses[(indexAfter (n := 34) 26 (indexFromSlice (0 : Fin ((8 + 15) / 16))
        ⟨2, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 34) 26 (indexFromSlice (0 : Fin ((8 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice0Cell3 : Row026From000Claim (indexAfter (n := 34) 26 (indexFromSlice
    (0 : Fin ((8 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 34) 26 (indexFromSlice (0 : Fin ((8 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template51
      (Row026From000Witnesses[(indexAfter (n := 34) 26 (indexFromSlice (0 : Fin ((8 + 15) / 16))
        ⟨3, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 34) 26 (indexFromSlice (0 : Fin ((8 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice0Cell4 : Row026From000Claim (indexAfter (n := 34) 26 (indexFromSlice
    (0 : Fin ((8 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 34) 26 (indexFromSlice (0 : Fin ((8 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template51
      (Row026From000Witnesses[(indexAfter (n := 34) 26 (indexFromSlice (0 : Fin ((8 + 15) / 16))
        ⟨4, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 34) 26 (indexFromSlice (0 : Fin ((8 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice0Cell5 : Row026From000Claim (indexAfter (n := 34) 26 (indexFromSlice
    (0 : Fin ((8 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 34) 26 (indexFromSlice (0 : Fin ((8 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template52
      (Row026From000Witnesses[(indexAfter (n := 34) 26 (indexFromSlice (0 : Fin ((8 + 15) / 16))
        ⟨5, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 34) 26 (indexFromSlice (0 : Fin ((8 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice0Cell6 : Row026From000Claim (indexAfter (n := 34) 26 (indexFromSlice
    (0 : Fin ((8 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 34) 26 (indexFromSlice (0 : Fin ((8 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template53
      (Row026From000Witnesses[(indexAfter (n := 34) 26 (indexFromSlice (0 : Fin ((8 + 15) / 16))
        ⟨6, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 34) 26 (indexFromSlice (0 : Fin ((8 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice0Cell7 : Row026From000Claim (indexAfter (n := 34) 26 (indexFromSlice
    (0 : Fin ((8 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 34) 26 (indexFromSlice (0 : Fin ((8 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template52
      (Row026From000Witnesses[(indexAfter (n := 34) 26 (indexFromSlice (0 : Fin ((8 + 15) / 16))
        ⟨7, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 34) 26 (indexFromSlice (0 : Fin ((8 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice0 : ∀ j : Fin (indexSliceWidth 8 (0 : Fin ((8 + 15) / 16))),
    Row026From000Claim (indexAfter (n := 34) 26 (indexFromSlice (0 : Fin ((8 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row026From000Slice0Cell0
  · exact Row026From000Slice0Cell1
  · exact Row026From000Slice0Cell2
  · exact Row026From000Slice0Cell3
  · exact Row026From000Slice0Cell4
  · exact Row026From000Slice0Cell5
  · exact Row026From000Slice0Cell6
  · exact Row026From000Slice0Cell7

theorem Row026From000Tail : ∀ j : Fin 8, Row026From000Claim (indexAfter (n := 34) 26 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row026From000Slice0

theorem Row026From000Check : ∀ j : Fin 34, 26 ≤ j.val + 0 → Row026From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 26) Row026From000Tail j hupper


theorem Row026From000OK (j : Fin 34) (hupper : 26 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 26).val] = some F ∧
      decodeFlag root block.flags[(Row026From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row026From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row026From000Check j hupper)



/-- The pattern keys and flag relabelings for row 027 starting at column 000. -/
noncomputable def Row027From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v19916 v23575 v27656 v32419 v27656 v32419 v38827 v40912 v23561 v438\
    29 v32296 v43909 v32296 v43909 v38870 v44217;v19911 v23576 v27646 v32420 v27663 v32430 v38804 \
    v40914 v23555 v43822 v32278 v43878 v32288 v43900 v38847 v44193;v19919 v23577 v27659 v32422 v27\
    673 v32432 v38820 v40922 v23565 v43826 v32300 v43893 v32309 v43905 v38863 v44211;v19918 v2357\
    9 v27658 v32426 v27670 v32434 v38829 v40920 v23563 v43831 v32298 v43911 v32304 v43915 v38872 v\
    44221;v09524 v12757 v12530 v13012;v18625 v22904 v27297 v29113 v25854 v30450 v37214 v37270 v282\
    63 v38254 v37214 v40969 v32203 v38493 v40987 v41575;v09590 v12771 v12579 v12948"

/-- The serialization and relabeling witnesses for row 027 from column 000. -/
noncomputable def Row027From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v19916/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0001.maskMove203 v23575/EN.Certificate.ReplayGluingRows.Block071.\
      SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove228 v27656/EN.Certificate.ReplayGluing\
      Rows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove239 v32419/EN.Certificat\
      e.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove257 v27656\
      /EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
      Move268 v32419/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0002.maskMove281 v38827/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0002.maskMove297 v40912/EN.Certificate.ReplayGluingRows.Block071.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove316 v23561/EN.Certificate.ReplayGluingRows\
      .Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove332 v43829/EN.Certificate.Re\
      playGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove358 v32296/EN.\
      Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
      372 v43909/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0003.maskMove390 v32296/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0003.maskMove406 v43909/EN.Certificate.ReplayGluingRows.Block071.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0003.maskMove419 v38870/EN.Certificate.ReplayGluingRows.Blo\
      ck071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove433 v44217/EN.Certificate.Replay\
      GluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove448;v19911/EN.Cert\
      ificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove204 \
      v23576/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      1.maskMove227 v27646/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mas\
      kMoves.Part0001.maskMove239 v32420/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0002.maskMove256 v27663/EN.Certificate.ReplayGluingRows.Block07\
      1.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v32430/EN.Certificate.ReplayGlui\
      ngRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v38804/EN.Certific\
      ate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove298 v409\
      14/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
      skMove315 v23555/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMov\
      es.Part0002.maskMove333 v43822/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0002.maskMove357 v32278/EN.Certificate.ReplayGluingRows.Block071.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove372 v43878/EN.Certificate.ReplayGluingRo\
      ws.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v32288/EN.Certificate.\
      ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove406 v43900/E\
      N.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
      ve419 v38847/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.P\
      art0003.maskMove434 v44193/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1\
      b7.MaskMoves.Part0003.maskMove449;v19919/EN.Certificate.ReplayGluingRows.Block071.Shared\
      Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove204 v23577/EN.Certificate.ReplayGluingRows.B\
      lock071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove227 v27659/EN.Certificate.Repl\
      ayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove239 v32422/EN.Ce\
      rtificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove25\
      6 v27673/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      002.maskMove268 v32432/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.M\
      askMoves.Part0002.maskMove281 v38820/EN.Certificate.ReplayGluingRows.Block071.SharedRows\
      b657caa4c1b7.MaskMoves.Part0002.maskMove298 v40922/EN.Certificate.ReplayGluingRows.Block\
      071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove315 v23565/EN.Certificate.ReplayGl\
      uingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove333 v43826/EN.Certif\
      icate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove357 v3\
      2300/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
      maskMove372 v43893/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskM\
      oves.Part0003.maskMove389 v32309/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0003.maskMove406 v43905/EN.Certificate.ReplayGluingRows.Block071.\
      SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove419 v38863/EN.Certificate.ReplayGluing\
      Rows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove434 v44211/EN.Certificat\
      e.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove449;v19918\
      /EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
      Move203 v23579/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0001.maskMove226 v27658/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0001.maskMove239 v32426/EN.Certificate.ReplayGluingRows.Block071.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 v27670/EN.Certificate.ReplayGluingRows\
      .Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v32434/EN.Certificate.Re\
      playGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v38829/EN.\
      Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
      297 v40920/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0002.maskMove315 v23563/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0002.maskMove332 v43831/EN.Certificate.ReplayGluingRows.Block071.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0002.maskMove356 v32298/EN.Certificate.ReplayGluingRows.Blo\
      ck071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove372 v43911/EN.Certificate.Replay\
      GluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v32304/EN.Cert\
      ificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove406 \
      v43915/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      3.maskMove419 v38872/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mas\
      kMoves.Part0003.maskMove433 v44221/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0003.maskMove448;v09524/EN.Certificate.ReplayGluingRows.Block07\
      1.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove83 v12757/EN.Certificate.ReplayGluin\
      gRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove140 v12530/EN.Certifica\
      te.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove174 v1301\
      2/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mas\
      kMove190;v18625/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMove\
      s.Part0001.maskMove208 v22904/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa\
      4c1b7.MaskMoves.Part0001.maskMove232 v27297/EN.Certificate.ReplayGluingRows.Block071.Sha\
      redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v29113/EN.Certificate.ReplayGluingRow\
      s.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove260 v25854/EN.Certificate.R\
      eplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove271 v30450/EN\
      .Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMov\
      e284 v37214/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Pa\
      rt0002.maskMove302 v37270/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b\
      7.MaskMoves.Part0002.maskMove320 v28263/EN.Certificate.ReplayGluingRows.Block071.SharedR\
      owsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v38254/EN.Certificate.ReplayGluingRows.Bl\
      ock071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove363 v37214/EN.Certificate.Repla\
      yGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove378 v40969/EN.Cer\
      tificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove39\
      4 v32203/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      003.maskMove410 v38493/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.M\
      askMoves.Part0003.maskMove422 v40987/EN.Certificate.ReplayGluingRows.Block071.SharedRows\
      b657caa4c1b7.MaskMoves.Part0003.maskMove439 v41575/EN.Certificate.ReplayGluingRows.Block\
      071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453;v09590/EN.Certificate.ReplayGl\
      uingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove83 v12771/EN.Certifi\
      cate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove141 v12\
      579/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
      askMove176 v12948/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMo\
      ves.Part0001.maskMove191"

/-- The block column at an offset from column 000 in row 027. -/
noncomputable def Row027From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 027 from column 000. -/
abbrev Row027From000Claim (j : Fin 34) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 27) (Row027From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row027From000Witnesses[j.val]?.getD []) (Row027From000[j.val]?.getD ([], [])).1 = true

theorem Row027From000Slice0Cell0 : Row027From000Claim (indexAfter (n := 34) 27 (indexFromSlice
    (0 : Fin ((7 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 34) 27 (indexFromSlice (0 : Fin ((7 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template51
      (Row027From000Witnesses[(indexAfter (n := 34) 27 (indexFromSlice (0 : Fin ((7 + 15) / 16))
        ⟨0, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 34) 27 (indexFromSlice (0 : Fin ((7 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice0Cell1 : Row027From000Claim (indexAfter (n := 34) 27 (indexFromSlice
    (0 : Fin ((7 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 34) 27 (indexFromSlice (0 : Fin ((7 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template51
      (Row027From000Witnesses[(indexAfter (n := 34) 27 (indexFromSlice (0 : Fin ((7 + 15) / 16))
        ⟨1, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 34) 27 (indexFromSlice (0 : Fin ((7 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice0Cell2 : Row027From000Claim (indexAfter (n := 34) 27 (indexFromSlice
    (0 : Fin ((7 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 34) 27 (indexFromSlice (0 : Fin ((7 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template51
      (Row027From000Witnesses[(indexAfter (n := 34) 27 (indexFromSlice (0 : Fin ((7 + 15) / 16))
        ⟨2, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 34) 27 (indexFromSlice (0 : Fin ((7 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice0Cell3 : Row027From000Claim (indexAfter (n := 34) 27 (indexFromSlice
    (0 : Fin ((7 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 34) 27 (indexFromSlice (0 : Fin ((7 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template51
      (Row027From000Witnesses[(indexAfter (n := 34) 27 (indexFromSlice (0 : Fin ((7 + 15) / 16))
        ⟨3, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 34) 27 (indexFromSlice (0 : Fin ((7 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice0Cell4 : Row027From000Claim (indexAfter (n := 34) 27 (indexFromSlice
    (0 : Fin ((7 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 34) 27 (indexFromSlice (0 : Fin ((7 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template52
      (Row027From000Witnesses[(indexAfter (n := 34) 27 (indexFromSlice (0 : Fin ((7 + 15) / 16))
        ⟨4, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 34) 27 (indexFromSlice (0 : Fin ((7 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice0Cell5 : Row027From000Claim (indexAfter (n := 34) 27 (indexFromSlice
    (0 : Fin ((7 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 34) 27 (indexFromSlice (0 : Fin ((7 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template53
      (Row027From000Witnesses[(indexAfter (n := 34) 27 (indexFromSlice (0 : Fin ((7 + 15) / 16))
        ⟨5, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 34) 27 (indexFromSlice (0 : Fin ((7 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice0Cell6 : Row027From000Claim (indexAfter (n := 34) 27 (indexFromSlice
    (0 : Fin ((7 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 34) 27 (indexFromSlice (0 : Fin ((7 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template52
      (Row027From000Witnesses[(indexAfter (n := 34) 27 (indexFromSlice (0 : Fin ((7 + 15) / 16))
        ⟨6, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 34) 27 (indexFromSlice (0 : Fin ((7 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice0 : ∀ j : Fin (indexSliceWidth 7 (0 : Fin ((7 + 15) / 16))),
    Row027From000Claim (indexAfter (n := 34) 27 (indexFromSlice (0 : Fin ((7 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row027From000Slice0Cell0
  · exact Row027From000Slice0Cell1
  · exact Row027From000Slice0Cell2
  · exact Row027From000Slice0Cell3
  · exact Row027From000Slice0Cell4
  · exact Row027From000Slice0Cell5
  · exact Row027From000Slice0Cell6

theorem Row027From000Tail : ∀ j : Fin 7, Row027From000Claim (indexAfter (n := 34) 27 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row027From000Slice0

theorem Row027From000Check : ∀ j : Fin 34, 27 ≤ j.val + 0 → Row027From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 27) Row027From000Tail j hupper


theorem Row027From000OK (j : Fin 34) (hupper : 27 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 27).val] = some F ∧
      decodeFlag root block.flags[(Row027From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row027From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row027From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block071.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block071.Rows024From000

open EN.Certificate.ReplayGluingRows.Block071
    EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 028 starting at column 000. -/
noncomputable def Row028From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v19910 v23581 v27647 v32438 v27647 v32438 v38799 v40924 v23554 v43\
    820 v32277 v43876 v32277 v43876 v38842 v44189;v19914 v23583 v27666 v32445 v27652 v32440 v3880\
    1 v40932 v23559 v43821 v32292 v43891 v32285 v43877 v38844 v44191;v19912 v23584 v27665 v32449 v\
    27649 v32441 v38806 v40930 v23556 v43823 v32290 v43902 v32280 v43880 v38849 v44197;v09517 v127\
    64 v12523 v12973;v18626 v22905 v27298 v29132 v25853 v30451 v37221 v37314 v28262 v38244 v37213 \
    v40985 v32170 v38469 v40974 v41579;v09564 v12803 v12560 v12936"

/-- The serialization and relabeling witnesses for row 028 from column 000. -/
noncomputable def Row028From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v19910/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove203 v23581/EN.Certificate.ReplayGluingRows.Block071.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove223 v27647/EN.Certificate.ReplayGluingRows.Block071.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove239 v32438/EN.Certificate.ReplayGluingRows.Blo\
    ck071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 v27647/EN.Certificate.ReplayGluing\
    Rows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v32438/EN.Certificate.Repl\
    ayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v38799/EN.Certific\
    ate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove297 v40924/EN.\
    Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove316 v2\
    3554/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve332 v43820/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove353 v32277/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove372 v43876/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove389 v32277/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove406 v43876/EN.Certificate.ReplayGluingRows.Block071.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove418 v38842/EN.Certificate.ReplayGluingRows.Block071.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove433 v44189/EN.Certificate.ReplayGluingRows.B\
    lock071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove448;v19914/EN.Certificate.ReplayGlui\
    ngRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove203 v23583/EN.Certificate.Re\
    playGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove223 v27666/EN.Certif\
    icate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove239 v32445/E\
    N.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 \
    v27652/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move268 v32440/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove280 v38801/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove297 v40932/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove315 v23559/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove332 v43821/EN.Certificate.ReplayGluingRows.Block071.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove353 v32292/EN.Certificate.ReplayGluingRows.Block07\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove372 v43891/EN.Certificate.ReplayGluingRows\
    .Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v32285/EN.Certificate.ReplayGl\
    uingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove406 v43877/EN.Certificate.\
    ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove418 v38844/EN.Cert\
    ificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove433 v44191\
    /EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove44\
    8;v19912/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove205 v23584/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove225 v27665/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove239 v32449/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove256 v27649/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove268 v32441/EN.Certificate.ReplayGluingRows.Block071.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v38806/EN.Certificate.ReplayGluingRows.Block\
    071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove297 v40930/EN.Certificate.ReplayGluingRo\
    ws.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove315 v23556/EN.Certificate.Replay\
    GluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove334 v43823/EN.Certificat\
    e.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove355 v32290/EN.Ce\
    rtificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove372 v439\
    02/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    389 v32280/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove406 v43880/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove418 v38849/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove433 v44197/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove448;v09517/EN.Certificate.ReplayGluingRows.Block071.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove83 v12764/EN.Certificate.ReplayGluingRows.Block071.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove140 v12523/EN.Certificate.ReplayGluingRows.Bloc\
    k071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove174 v12973/EN.Certificate.ReplayGluingR\
    ows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove190;v18626/EN.Certificate.Repla\
    yGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove208 v22905/EN.Certifica\
    te.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove232 v27298/EN.C\
    ertificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v29\
    132/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMov\
    e260 v25853/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002\
    .maskMove271 v30451/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0002.maskMove284 v37221/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0002.maskMove301 v37314/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0002.maskMove320 v28262/EN.Certificate.ReplayGluingRows.Block071.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0002.maskMove337 v38244/EN.Certificate.ReplayGluingRows.Block071.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove364 v37213/EN.Certificate.ReplayGluingRows.Bl\
    ock071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove378 v40985/EN.Certificate.ReplayGluin\
    gRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove395 v32170/EN.Certificate.Rep\
    layGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove410 v38469/EN.Certifi\
    cate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove422 v40974/EN\
    .Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove439 v\
    41579/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskM\
    ove454;v09564/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove83 v12803/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove142 v12560/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove177 v12936/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove190"

/-- The block column at an offset from column 000 in row 028. -/
noncomputable def Row028From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 028 from column 000. -/
abbrev Row028From000Claim (j : Fin 34) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 28) (Row028From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row028From000Witnesses[j.val]?.getD []) (Row028From000[j.val]?.getD ([], [])).1 = true

theorem Row028From000Slice0Cell0 : Row028From000Claim (indexAfter (n := 34) 28 (indexFromSlice
    (0 : Fin ((6 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 34) 28 (indexFromSlice (0 : Fin ((6 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template51
      (Row028From000Witnesses[(indexAfter (n := 34) 28 (indexFromSlice (0 : Fin ((6 + 15) / 16))
        ⟨0, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 34) 28 (indexFromSlice (0 : Fin ((6 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice0Cell1 : Row028From000Claim (indexAfter (n := 34) 28 (indexFromSlice
    (0 : Fin ((6 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 34) 28 (indexFromSlice (0 : Fin ((6 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template51
      (Row028From000Witnesses[(indexAfter (n := 34) 28 (indexFromSlice (0 : Fin ((6 + 15) / 16))
        ⟨1, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 34) 28 (indexFromSlice (0 : Fin ((6 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice0Cell2 : Row028From000Claim (indexAfter (n := 34) 28 (indexFromSlice
    (0 : Fin ((6 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 34) 28 (indexFromSlice (0 : Fin ((6 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template51
      (Row028From000Witnesses[(indexAfter (n := 34) 28 (indexFromSlice (0 : Fin ((6 + 15) / 16))
        ⟨2, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 34) 28 (indexFromSlice (0 : Fin ((6 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice0Cell3 : Row028From000Claim (indexAfter (n := 34) 28 (indexFromSlice
    (0 : Fin ((6 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 34) 28 (indexFromSlice (0 : Fin ((6 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template52
      (Row028From000Witnesses[(indexAfter (n := 34) 28 (indexFromSlice (0 : Fin ((6 + 15) / 16))
        ⟨3, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 34) 28 (indexFromSlice (0 : Fin ((6 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice0Cell4 : Row028From000Claim (indexAfter (n := 34) 28 (indexFromSlice
    (0 : Fin ((6 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 34) 28 (indexFromSlice (0 : Fin ((6 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template53
      (Row028From000Witnesses[(indexAfter (n := 34) 28 (indexFromSlice (0 : Fin ((6 + 15) / 16))
        ⟨4, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 34) 28 (indexFromSlice (0 : Fin ((6 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice0Cell5 : Row028From000Claim (indexAfter (n := 34) 28 (indexFromSlice
    (0 : Fin ((6 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 34) 28 (indexFromSlice (0 : Fin ((6 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template52
      (Row028From000Witnesses[(indexAfter (n := 34) 28 (indexFromSlice (0 : Fin ((6 + 15) / 16))
        ⟨5, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 34) 28 (indexFromSlice (0 : Fin ((6 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice0 : ∀ j : Fin (indexSliceWidth 6 (0 : Fin ((6 + 15) / 16))),
    Row028From000Claim (indexAfter (n := 34) 28 (indexFromSlice (0 : Fin ((6 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row028From000Slice0Cell0
  · exact Row028From000Slice0Cell1
  · exact Row028From000Slice0Cell2
  · exact Row028From000Slice0Cell3
  · exact Row028From000Slice0Cell4
  · exact Row028From000Slice0Cell5

theorem Row028From000Tail : ∀ j : Fin 6, Row028From000Claim (indexAfter (n := 34) 28 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row028From000Slice0

theorem Row028From000Check : ∀ j : Fin 34, 28 ≤ j.val + 0 → Row028From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 28) Row028From000Tail j hupper


theorem Row028From000OK (j : Fin 34) (hupper : 28 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 28).val] = some F ∧
      decodeFlag root block.flags[(Row028From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row028From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row028From000Check j hupper)



/-- The pattern keys and flag relabelings for row 029 starting at column 000. -/
noncomputable def Row029From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v19924 v23586 v27685 v32451 v27685 v32451 v38817 v40953 v23573 v4\
    3825 v32327 v43892 v32327 v43892 v38860 v44209;v19922 v23587 v27682 v32458 v27677 v32452 v3882\
    2 v40951 v23569 v43827 v32320 v43907 v32313 v43895 v38865 v44215;v09531 v12778 v12540 v12992;v\
    18615 v22894 v27293 v29098 v25841 v30429 v37211 v37300 v28259 v38237 v37209 v40979 v32161 v384\
    54 v40959 v41555;v09610 v12807 v12574 v12942"

/-- The serialization and relabeling witnesses for row 029 from column 000. -/
noncomputable def Row029From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v19924/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove203 v23586/EN.Certificate.ReplayGluingRows.Block071.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0001.maskMove223 v27685/EN.Certificate.ReplayGluingRows.Block071.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove239 v32451/EN.Certificate.ReplayGluingRows.Bl\
    ock071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 v27685/EN.Certificate.ReplayGluin\
    gRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v32451/EN.Certificate.Rep\
    layGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v38817/EN.Certifi\
    cate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove297 v40953/EN\
    .Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove316 v\
    23573/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskM\
    ove332 v43825/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    02.maskMove353 v32327/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0002.maskMove372 v43892/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0003.maskMove389 v32327/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0003.maskMove406 v43892/EN.Certificate.ReplayGluingRows.Block071.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0003.maskMove418 v38860/EN.Certificate.ReplayGluingRows.Block071\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove433 v44209/EN.Certificate.ReplayGluingRows.\
    Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove448;v19922/EN.Certificate.ReplayGlu\
    ingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove205 v23587/EN.Certificate.R\
    eplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove225 v27682/EN.Certi\
    ficate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove239 v32458/\
    EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove25\
    6 v27677/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove268 v32452/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove280 v38822/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove297 v40951/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove316 v23569/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove334 v43827/EN.Certificate.ReplayGluingRows.Block071.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove355 v32320/EN.Certificate.ReplayGluingRows.Block\
    071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove372 v43907/EN.Certificate.ReplayGluingRo\
    ws.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v32313/EN.Certificate.Replay\
    GluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove406 v43895/EN.Certificat\
    e.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove418 v38865/EN.Ce\
    rtificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove433 v442\
    15/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    448;v09531/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove84 v12778/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0001.maskMove140 v12540/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0001.maskMove175 v12992/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0001.maskMove190;v18615/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0001.maskMove209 v22894/EN.Certificate.ReplayGluingRows.Block071.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove232 v27293/EN.Certificate.ReplayGluingRows.Bloc\
    k071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove245 v29098/EN.Certificate.ReplayGluingR\
    ows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove260 v25841/EN.Certificate.Repla\
    yGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v30429/EN.Certifica\
    te.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove284 v37211/EN.C\
    ertificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove303 v37\
    300/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMov\
    e320 v28259/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002\
    .maskMove337 v38237/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0002.maskMove363 v37209/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0002.maskMove378 v40979/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0003.maskMove394 v32161/EN.Certificate.ReplayGluingRows.Block071.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0003.maskMove410 v38454/EN.Certificate.ReplayGluingRows.Block071.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove422 v40959/EN.Certificate.ReplayGluingRows.Bl\
    ock071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove439 v41555/EN.Certificate.ReplayGluin\
    gRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove454;v09610/EN.Certificate.Rep\
    layGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove83 v12807/EN.Certific\
    ate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove142 v12574/EN.\
    Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove177 v1\
    2942/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve190"

/-- The block column at an offset from column 000 in row 029. -/
noncomputable def Row029From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 029 from column 000. -/
abbrev Row029From000Claim (j : Fin 34) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 29) (Row029From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row029From000Witnesses[j.val]?.getD []) (Row029From000[j.val]?.getD ([], [])).1 = true

theorem Row029From000Slice0Cell0 : Row029From000Claim (indexAfter (n := 34) 29 (indexFromSlice
    (0 : Fin ((5 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 34) 29 (indexFromSlice (0 : Fin ((5 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template51
      (Row029From000Witnesses[(indexAfter (n := 34) 29 (indexFromSlice (0 : Fin ((5 + 15) / 16))
        ⟨0, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 34) 29 (indexFromSlice (0 : Fin ((5 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice0Cell1 : Row029From000Claim (indexAfter (n := 34) 29 (indexFromSlice
    (0 : Fin ((5 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 34) 29 (indexFromSlice (0 : Fin ((5 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template51
      (Row029From000Witnesses[(indexAfter (n := 34) 29 (indexFromSlice (0 : Fin ((5 + 15) / 16))
        ⟨1, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 34) 29 (indexFromSlice (0 : Fin ((5 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice0Cell2 : Row029From000Claim (indexAfter (n := 34) 29 (indexFromSlice
    (0 : Fin ((5 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 34) 29 (indexFromSlice (0 : Fin ((5 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template52
      (Row029From000Witnesses[(indexAfter (n := 34) 29 (indexFromSlice (0 : Fin ((5 + 15) / 16))
        ⟨2, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 34) 29 (indexFromSlice (0 : Fin ((5 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice0Cell3 : Row029From000Claim (indexAfter (n := 34) 29 (indexFromSlice
    (0 : Fin ((5 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 34) 29 (indexFromSlice (0 : Fin ((5 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template53
      (Row029From000Witnesses[(indexAfter (n := 34) 29 (indexFromSlice (0 : Fin ((5 + 15) / 16))
        ⟨3, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 34) 29 (indexFromSlice (0 : Fin ((5 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice0Cell4 : Row029From000Claim (indexAfter (n := 34) 29 (indexFromSlice
    (0 : Fin ((5 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 34) 29 (indexFromSlice (0 : Fin ((5 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template52
      (Row029From000Witnesses[(indexAfter (n := 34) 29 (indexFromSlice (0 : Fin ((5 + 15) / 16))
        ⟨4, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 34) 29 (indexFromSlice (0 : Fin ((5 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice0 : ∀ j : Fin (indexSliceWidth 5 (0 : Fin ((5 + 15) / 16))),
    Row029From000Claim (indexAfter (n := 34) 29 (indexFromSlice (0 : Fin ((5 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row029From000Slice0Cell0
  · exact Row029From000Slice0Cell1
  · exact Row029From000Slice0Cell2
  · exact Row029From000Slice0Cell3
  · exact Row029From000Slice0Cell4

theorem Row029From000Tail : ∀ j : Fin 5, Row029From000Claim (indexAfter (n := 34) 29 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row029From000Slice0

theorem Row029From000Check : ∀ j : Fin 34, 29 ≤ j.val + 0 → Row029From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 29) Row029From000Tail j hupper


theorem Row029From000OK (j : Fin 34) (hupper : 29 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 29).val] = some F ∧
      decodeFlag root block.flags[(Row029From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row029From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row029From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block071.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block071.Rows024From000

open EN.Certificate.ReplayGluingRows.Block071
    EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 030 starting at column 000. -/
noncomputable def Row030From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v19921 v23589 v27676 v32462 v27676 v32462 v38831 v40949 v23567 v\
    43833 v32311 v43919 v32311 v43919 v38874 v44228;v09524 v12794 v12530 v13018;v18625 v22906 v272\
    97 v29119 v25854 v30452 v37214 v37279 v28257 v38251 v37206 v40960 v32201 v38487 v40978 v41557;\
    v09597 v12813 v12583 v12955"

/-- The serialization and relabeling witnesses for row 030 from column 000. -/
noncomputable def Row030From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v19921/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb\
      657caa4c1b7.MaskMoves.Part0001.maskMove203 v23589/EN.Certificate.ReplayGluingRows.Block0\
      71.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove223 v27676/EN.Certificate.ReplayGlu\
      ingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove239 v32462/EN.Certifi\
      cate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 v27\
      676/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.m\
      askMove268 v32462/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMo\
      ves.Part0002.maskMove280 v38831/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657c\
      aa4c1b7.MaskMoves.Part0002.maskMove297 v40949/EN.Certificate.ReplayGluingRows.Block071.S\
      haredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove316 v23567/EN.Certificate.ReplayGluingR\
      ows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove332 v43833/EN.Certificate\
      .ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove353 v32311/\
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskM\
      ove372 v43919/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.\
      Part0003.maskMove389 v32311/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c\
      1b7.MaskMoves.Part0003.maskMove406 v43919/EN.Certificate.ReplayGluingRows.Block071.Share\
      dRowsb657caa4c1b7.MaskMoves.Part0003.maskMove418 v38874/EN.Certificate.ReplayGluingRows.\
      Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove433 v44228/EN.Certificate.Rep\
      layGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove448;v09524/EN.C\
      ertificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove8\
      4 v12794/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      001.maskMove140 v12530/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.M\
      askMoves.Part0001.maskMove175 v13018/EN.Certificate.ReplayGluingRows.Block071.SharedRows\
      b657caa4c1b7.MaskMoves.Part0001.maskMove190;v18625/EN.Certificate.ReplayGluingRows.Block\
      071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove209 v22906/EN.Certificate.ReplayGl\
      uingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove232 v27297/EN.Certif\
      icate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove244 v2\
      9119/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
      maskMove260 v25854/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskM\
      oves.Part0002.maskMove272 v30452/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0002.maskMove284 v37214/EN.Certificate.ReplayGluingRows.Block071.\
      SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove304 v37279/EN.Certificate.ReplayGluing\
      Rows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove320 v28257/EN.Certificat\
      e.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v38251\
      /EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
      Move363 v37206/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0002.maskMove379 v40960/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0003.maskMove394 v32201/EN.Certificate.ReplayGluingRows.Block071.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove410 v38487/EN.Certificate.ReplayGluingRows\
      .Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove422 v40978/EN.Certificate.Re\
      playGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove439 v41557/EN.\
      Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
      453;v09597/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0000.maskMove84 v12813/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.\
      MaskMoves.Part0001.maskMove142 v12583/EN.Certificate.ReplayGluingRows.Block071.SharedRow\
      sb657caa4c1b7.MaskMoves.Part0001.maskMove176 v12955/EN.Certificate.ReplayGluingRows.Bloc\
      k071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove190"

/-- The block column at an offset from column 000 in row 030. -/
noncomputable def Row030From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 030 from column 000. -/
abbrev Row030From000Claim (j : Fin 34) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 30) (Row030From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row030From000Witnesses[j.val]?.getD []) (Row030From000[j.val]?.getD ([], [])).1 = true

theorem Row030From000Slice0Cell0 : Row030From000Claim (indexAfter (n := 34) 30 (indexFromSlice
    (0 : Fin ((4 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 30) (Row030From000Column (indexAfter
    (n := 34) 30 (indexFromSlice (0 : Fin ((4 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template51
      (Row030From000Witnesses[(indexAfter (n := 34) 30 (indexFromSlice (0 : Fin ((4 + 15) / 16))
        ⟨0, by decide⟩)).val]?.getD [])
      (Row030From000[(indexAfter (n := 34) 30 (indexFromSlice (0 : Fin ((4 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row030From000Slice0Cell1 : Row030From000Claim (indexAfter (n := 34) 30 (indexFromSlice
    (0 : Fin ((4 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 30) (Row030From000Column (indexAfter
    (n := 34) 30 (indexFromSlice (0 : Fin ((4 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template52
      (Row030From000Witnesses[(indexAfter (n := 34) 30 (indexFromSlice (0 : Fin ((4 + 15) / 16))
        ⟨1, by decide⟩)).val]?.getD [])
      (Row030From000[(indexAfter (n := 34) 30 (indexFromSlice (0 : Fin ((4 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row030From000Slice0Cell2 : Row030From000Claim (indexAfter (n := 34) 30 (indexFromSlice
    (0 : Fin ((4 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 30) (Row030From000Column (indexAfter
    (n := 34) 30 (indexFromSlice (0 : Fin ((4 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template53
      (Row030From000Witnesses[(indexAfter (n := 34) 30 (indexFromSlice (0 : Fin ((4 + 15) / 16))
        ⟨2, by decide⟩)).val]?.getD [])
      (Row030From000[(indexAfter (n := 34) 30 (indexFromSlice (0 : Fin ((4 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row030From000Slice0Cell3 : Row030From000Claim (indexAfter (n := 34) 30 (indexFromSlice
    (0 : Fin ((4 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 30) (Row030From000Column (indexAfter
    (n := 34) 30 (indexFromSlice (0 : Fin ((4 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template52
      (Row030From000Witnesses[(indexAfter (n := 34) 30 (indexFromSlice (0 : Fin ((4 + 15) / 16))
        ⟨3, by decide⟩)).val]?.getD [])
      (Row030From000[(indexAfter (n := 34) 30 (indexFromSlice (0 : Fin ((4 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row030From000Slice0 : ∀ j : Fin (indexSliceWidth 4 (0 : Fin ((4 + 15) / 16))),
    Row030From000Claim (indexAfter (n := 34) 30 (indexFromSlice (0 : Fin ((4 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row030From000Slice0Cell0
  · exact Row030From000Slice0Cell1
  · exact Row030From000Slice0Cell2
  · exact Row030From000Slice0Cell3

theorem Row030From000Tail : ∀ j : Fin 4, Row030From000Claim (indexAfter (n := 34) 30 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row030From000Slice0

theorem Row030From000Check : ∀ j : Fin 34, 30 ≤ j.val + 0 → Row030From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 30) Row030From000Tail j hupper


theorem Row030From000OK (j : Fin 34) (hupper : 30 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 30).val] = some F ∧
      decodeFlag root block.flags[(Row030From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row030From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row030From000Check j hupper)



/-- The pattern keys and flag relabelings for row 031 starting at column 000. -/
noncomputable def Row031From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01382 v02154;v04249 v05868 v06303 v08765;v01402 v02186"

/-- The serialization and relabeling witnesses for row 031 from column 000. -/
noncomputable def Row031From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01382/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0000.maskMove21 v02154/EN.Certificate.ReplayGluingRows.Block071.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0000.maskMove41;v04249/EN.Certificate.ReplayGluingRows.Block071.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove75 v05868/EN.Certificate.ReplayGluingRows.Blo\
    ck071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove106 v06303/EN.Certificate.ReplayGluing\
    Rows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove132 v08765/EN.Certificate.Repl\
    ayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove163;v01402/EN.Certific\
    ate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove22 v02186/EN.C\
    ertificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove42"

/-- The block column at an offset from column 000 in row 031. -/
noncomputable def Row031From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 031 from column 000. -/
abbrev Row031From000Claim (j : Fin 34) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 31) (Row031From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row031From000Witnesses[j.val]?.getD []) (Row031From000[j.val]?.getD ([], [])).1 = true

theorem Row031From000Slice0Cell0 : Row031From000Claim (indexAfter (n := 34) 31 (indexFromSlice
    (0 : Fin ((3 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 31) (Row031From000Column (indexAfter
    (n := 34) 31 (indexFromSlice (0 : Fin ((3 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template54
      (Row031From000Witnesses[(indexAfter (n := 34) 31 (indexFromSlice (0 : Fin ((3 + 15) / 16))
        ⟨0, by decide⟩)).val]?.getD [])
      (Row031From000[(indexAfter (n := 34) 31 (indexFromSlice (0 : Fin ((3 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row031From000Slice0Cell1 : Row031From000Claim (indexAfter (n := 34) 31 (indexFromSlice
    (0 : Fin ((3 + 15) / 16)) ⟨1, by decide⟩)) := by
  decide +kernel

theorem Row031From000Slice0Cell2 : Row031From000Claim (indexAfter (n := 34) 31 (indexFromSlice
    (0 : Fin ((3 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 31) (Row031From000Column (indexAfter
    (n := 34) 31 (indexFromSlice (0 : Fin ((3 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template54
      (Row031From000Witnesses[(indexAfter (n := 34) 31 (indexFromSlice (0 : Fin ((3 + 15) / 16))
        ⟨2, by decide⟩)).val]?.getD [])
      (Row031From000[(indexAfter (n := 34) 31 (indexFromSlice (0 : Fin ((3 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row031From000Slice0 : ∀ j : Fin (indexSliceWidth 3 (0 : Fin ((3 + 15) / 16))),
    Row031From000Claim (indexAfter (n := 34) 31 (indexFromSlice (0 : Fin ((3 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row031From000Slice0Cell0
  · exact Row031From000Slice0Cell1
  · exact Row031From000Slice0Cell2

theorem Row031From000Tail : ∀ j : Fin 3, Row031From000Claim (indexAfter (n := 34) 31 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row031From000Slice0

theorem Row031From000Check : ∀ j : Fin 34, 31 ≤ j.val + 0 → Row031From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 31) Row031From000Tail j hupper


theorem Row031From000OK (j : Fin 34) (hupper : 31 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 31).val] = some F ∧
      decodeFlag root block.flags[(Row031From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row031From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row031From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block071.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block071.Rows032From000

open EN.Certificate.ReplayGluingRows.Block071
    EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 032 starting at column 000. -/
noncomputable def Row032From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16045 v16482 v16966 v18551 v16966 v18551 v24221 v26438 v1728\
    4 v24276 v19522 v26737 v19522 v26737 v26993 v36790;v04244 v05856 v06310 v08772"

/-- The serialization and relabeling witnesses for row 032 from column 000. -/
noncomputable def Row032From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16045/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove210 v16482/EN.Certificate.ReplayGluingRows.Block071.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove233 v16966/EN.Certificate.ReplayGluingRows.Block07\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove246 v18551/EN.Certificate.ReplayGluingRows\
    .Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove261 v16966/EN.Certificate.ReplayGl\
    uingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove273 v18551/EN.Certificate.\
    ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove285 v24221/EN.Cert\
    ificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove305 v26438\
    /EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove32\
    1 v17284/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove338 v24276/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove365 v19522/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove380 v26737/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove396 v19522/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove411 v26737/EN.Certificate.ReplayGluingRows.Block071.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove423 v26993/EN.Certificate.ReplayGluingRows.Block\
    071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove440 v36790/EN.Certificate.ReplayGluingRo\
    ws.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove455;v04244/EN.Certificate.Replay\
    GluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove85 v05856/EN.Certificate\
    .ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove143 v06310/EN.Cer\
    tificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove178 v0877\
    2/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove1\
    92"

/-- The block column at an offset from column 000 in row 032. -/
noncomputable def Row032From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 032 from column 000. -/
abbrev Row032From000Claim (j : Fin 34) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 32) (Row032From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row032From000Witnesses[j.val]?.getD []) (Row032From000[j.val]?.getD ([], [])).1 = true

theorem Row032From000Slice0Cell0 : Row032From000Claim (indexAfter (n := 34) 32 (indexFromSlice
    (0 : Fin ((2 + 15) / 16)) ⟨0, by decide⟩)) := by
  decide +kernel

theorem Row032From000Slice0Cell1 : Row032From000Claim (indexAfter (n := 34) 32 (indexFromSlice
    (0 : Fin ((2 + 15) / 16)) ⟨1, by decide⟩)) := by
  decide +kernel

theorem Row032From000Slice0 : ∀ j : Fin (indexSliceWidth 2 (0 : Fin ((2 + 15) / 16))),
    Row032From000Claim (indexAfter (n := 34) 32 (indexFromSlice (0 : Fin ((2 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row032From000Slice0Cell0
  · exact Row032From000Slice0Cell1

theorem Row032From000Tail : ∀ j : Fin 2, Row032From000Claim (indexAfter (n := 34) 32 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row032From000Slice0

theorem Row032From000Check : ∀ j : Fin 34, 32 ≤ j.val + 0 → Row032From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 32) Row032From000Tail j hupper


theorem Row032From000OK (j : Fin 34) (hupper : 32 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 32).val] = some F ∧
      decodeFlag root block.flags[(Row032From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row032From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row032From000Check j hupper)



/-- The pattern keys and flag relabelings for row 033 starting at column 000. -/
noncomputable def Row033From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01440 v02265"

/-- The serialization and relabeling witnesses for row 033 from column 000. -/
noncomputable def Row033From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01440/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove21 v02265/EN.Certificate.ReplayGluingRows.Block071.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove41"

/-- The block column at an offset from column 000 in row 033. -/
noncomputable def Row033From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 033 from column 000. -/
abbrev Row033From000Claim (j : Fin 34) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 33) (Row033From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row033From000Witnesses[j.val]?.getD []) (Row033From000[j.val]?.getD ([], [])).1 = true

theorem Row033From000Slice0Cell0 : Row033From000Claim (indexAfter (n := 34) 33 (indexFromSlice
    (0 : Fin ((1 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 33) (Row033From000Column (indexAfter
    (n := 34) 33 (indexFromSlice (0 : Fin ((1 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template54
      (Row033From000Witnesses[(indexAfter (n := 34) 33 (indexFromSlice (0 : Fin ((1 + 15) / 16))
        ⟨0, by decide⟩)).val]?.getD [])
      (Row033From000[(indexAfter (n := 34) 33 (indexFromSlice (0 : Fin ((1 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row033From000Slice0 : ∀ j : Fin (indexSliceWidth 1 (0 : Fin ((1 + 15) / 16))),
    Row033From000Claim (indexAfter (n := 34) 33 (indexFromSlice (0 : Fin ((1 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row033From000Slice0Cell0

theorem Row033From000Tail : ∀ j : Fin 1, Row033From000Claim (indexAfter (n := 34) 33 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row033From000Slice0

theorem Row033From000Check : ∀ j : Fin 34, 33 ≤ j.val + 0 → Row033From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 33) Row033From000Tail j hupper


theorem Row033From000OK (j : Fin 34) (hupper : 33 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 33).val] = some F ∧
      decodeFlag root block.flags[(Row033From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row033From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row033From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block071.Rows032From000
end
end
end

/- ENReplay.Batches.GluingBlock071.B0000 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block071.Rows000From000

open EN.Certificate.ReplayGluingRows.Block071
    EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 000 starting at column 000. -/
noncomputable def Row000From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    "v01372 v02149;v01309 v02065;v01388 v02181;v02513 v02772;v02539 v02751;v02526 v02696;v02717 v03\
    055;v02586 v02882;v02675 v02979;v02738 v03000;v02732 v03065;v05581 v06508 v09666 v10247;v0260\
    1 v02892;v05504 v06417 v09631 v10233;v05588 v06515 v09673 v10254;v02685 v02989;v05595 v06529 v\
    09692 v10264;v02745 v03006;v05602 v06536 v09699 v10271;v01373 v02150;v07011 v09758 v08538 v100\
    30;v01310 v02066;v07017 v09765 v08556 v09995;v01389 v02182;v07024 v09774 v08563 v10016;v07031 \
    v09785 v08544 v10037;v07215 v09946 v12335 v12710;v07221 v09820 v12348 v12607;v07226 v09911 v12\
    341 v12678;v07233 v09974 v12365 v12728;v07240 v09960 v12353 v12717;v02521 v02773;v05466 v0833\
    2 v09600 v10044;v02546 v02752"

/-- The serialization and relabeling witnesses for row 000 from column 000. -/
noncomputable def Row000From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    "v01372/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
      .maskMove0 v02149/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMo\
      ves.Part0000.maskMove31;v01309/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0000.maskMove1 v02065/EN.Certificate.ReplayGluingRows.Block071.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove32;v01388/EN.Certificate.ReplayGluingRows.\
      Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove1 v02181/EN.Certificate.Repla\
      yGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove32;v02513/EN.Cert\
      ificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove16 v\
      02772/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
      .maskMove38;v02539/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskM\
      oves.Part0000.maskMove13 v02751/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657c\
      aa4c1b7.MaskMoves.Part0000.maskMove37;v02526/EN.Certificate.ReplayGluingRows.Block071.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove16 v02696/EN.Certificate.ReplayGluingRow\
      s.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove37;v02717/EN.Certificate.Re\
      playGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove19 v03055/EN.C\
      ertificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove3\
      9;v02586/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      000.maskMove19 v02882/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Ma\
      skMoves.Part0000.maskMove39;v02675/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0000.maskMove20 v02979/EN.Certificate.ReplayGluingRows.Block071\
      .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove39;v02738/EN.Certificate.ReplayGluing\
      Rows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove19 v03000/EN.Certificate\
      .ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove40;v02732/E\
      N.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
      ve19 v03065/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Pa\
      rt0000.maskMove39;v05581/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0000.maskMove54 v06508/EN.Certificate.ReplayGluingRows.Block071.SharedRow\
      sb657caa4c1b7.MaskMoves.Part0000.maskMove86 v09666/EN.Certificate.ReplayGluingRows.Block\
      071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove111 v10247/EN.Certificate.ReplayGl\
      uingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove144;v02601/EN.Certif\
      icate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove19 v02\
      892/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
      askMove39;v05504/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMov\
      es.Part0000.maskMove54 v06417/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa\
      4c1b7.MaskMoves.Part0000.maskMove86 v09631/EN.Certificate.ReplayGluingRows.Block071.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove112 v10233/EN.Certificate.ReplayGluingRows\
      .Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove145;v05588/EN.Certificate.Re\
      playGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove54 v06515/EN.C\
      ertificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove8\
      6 v09673/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      000.maskMove112 v10254/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.M\
      askMoves.Part0001.maskMove145;v02685/EN.Certificate.ReplayGluingRows.Block071.SharedRows\
      b657caa4c1b7.MaskMoves.Part0000.maskMove20 v02989/EN.Certificate.ReplayGluingRows.Block0\
      71.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove39;v05595/EN.Certificate.ReplayGlui\
      ngRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove54 v06529/EN.Certifica\
      te.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove86 v09692\
      /EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
      Move111 v10264/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0001.maskMove147;v02745/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0000.maskMove20 v03006/EN.Certificate.ReplayGluingRows.Block071.Share\
      dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove40;v05602/EN.Certificate.ReplayGluingRows.B\
      lock071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove54 v06536/EN.Certificate.Repla\
      yGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove86 v09699/EN.Cert\
      ificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove111 \
      v10271/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      1.maskMove148;v01373/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mas\
      kMoves.Part0000.maskMove0 v02150/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0000.maskMove31;v07011/EN.Certificate.ReplayGluingRows.Block071.S\
      haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove55 v09758/EN.Certificate.ReplayGluingRo\
      ws.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove87 v08538/EN.Certificate.R\
      eplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove113 v10030/EN\
      .Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMov\
      e149;v01310/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Pa\
      rt0000.maskMove1 v02066/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.\
      MaskMoves.Part0000.maskMove32;v07017/EN.Certificate.ReplayGluingRows.Block071.SharedRows\
      b657caa4c1b7.MaskMoves.Part0000.maskMove56 v09765/EN.Certificate.ReplayGluingRows.Block0\
      71.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove87 v08556/EN.Certificate.ReplayGlui\
      ngRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove114 v09995/EN.Certific\
      ate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove149;v013\
      89/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
      skMove1 v02182/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0000.maskMove32;v07024/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c\
      1b7.MaskMoves.Part0000.maskMove56 v09774/EN.Certificate.ReplayGluingRows.Block071.Shared\
      Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove87 v08563/EN.Certificate.ReplayGluingRows.Bl\
      ock071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove114 v10016/EN.Certificate.Repla\
      yGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove149;v07031/EN.Cer\
      tificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove55 \
      v09785/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      0.maskMove87 v08544/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mask\
      Moves.Part0000.maskMove113 v10037/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb65\
      7caa4c1b7.MaskMoves.Part0001.maskMove149;v07215/EN.Certificate.ReplayGluingRows.Block071\
      .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v09946/EN.Certificate.ReplayGluing\
      Rows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove90 v12335/EN.Certificate\
      .ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove115 v12710/\
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
      ove150;v07221/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.\
      Part0000.maskMove57 v09820/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1\
      b7.MaskMoves.Part0000.maskMove90 v12348/EN.Certificate.ReplayGluingRows.Block071.SharedR\
      owsb657caa4c1b7.MaskMoves.Part0000.maskMove115 v12607/EN.Certificate.ReplayGluingRows.Bl\
      ock071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove150;v07226/EN.Certificate.Repla\
      yGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove58 v09911/EN.Cert\
      ificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove90 v\
      12341/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
      .maskMove116 v12678/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mask\
      Moves.Part0001.maskMove150;v07233/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb65\
      7caa4c1b7.MaskMoves.Part0000.maskMove58 v09974/EN.Certificate.ReplayGluingRows.Block071.\
      SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove90 v12365/EN.Certificate.ReplayGluingR\
      ows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v12728/EN.Certificate\
      .ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove150;v07240/\
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
      ove57 v09960/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.P\
      art0000.maskMove90 v12353/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b\
      7.MaskMoves.Part0000.maskMove115 v12717/EN.Certificate.ReplayGluingRows.Block071.SharedR\
      owsb657caa4c1b7.MaskMoves.Part0001.maskMove150;v02521/EN.Certificate.ReplayGluingRows.Bl\
      ock071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove16 v02773/EN.Certificate.Replay\
      GluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove38;v05466/EN.Certi\
      ficate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove62 v0\
      8332/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
      maskMove92 v09600/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMo\
      ves.Part0000.maskMove119 v10044/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657c\
      aa4c1b7.MaskMoves.Part0001.maskMove152;v02546/EN.Certificate.ReplayGluingRows.Block071.S\
      haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove11 v02752/EN.Certificate.ReplayGluingRo\
      ws.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove37"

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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template0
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template0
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template0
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template9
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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
      65 v02861;v02662 v02958;v02675 v02958;v02656 v03044;v05546 v06466 v09624 v10226;v02580 v\
      02871;v05497 v06410 v09619 v10221;v05553 v06473 v09631 v10233;v02669 v02968;v05560 v0648\
      7 v09652 v10240;v02690 v02964;v05567 v06494 v09659 v10240;v01310 v02066;v07017 v09747 v0\
      8556 v09890;v01294 v02050;v07044 v09747 v08630 v09876;v01352 v02129;v07057 v09754 v0863\
      6 v09883;v07064 v09754 v08582 v09897;v07226 v09869 v12341 v12657;v07226 v09806 v12341 v1\
      2593;v07252 v09862 v12378 v12650;v07263 v09897 v12401 v12664;v07269 v09883 v12383 v12664\
      \x3bv02530 v02697;v05471 v08325 v09567 v09939;v02542 v02676"

/-- The serialization and relabeling witnesses for row 001 from column 000. -/
noncomputable def Row001From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";v01293/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mas\
    kMove0 v02049/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove31;v01351/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove0 v02128/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove31;v02526/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove11 v02696/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove38;v02539/EN.Certificate.ReplayGluingRows.Block071.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove12 v02675/EN.Certificate.ReplayGluingRows.Block07\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove38;v02539/EN.Certificate.ReplayGluingRows.\
    Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove17 v02662/EN.Certificate.ReplayGlui\
    ngRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove38;v02641/EN.Certificate.Rep\
    layGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove19 v03034/EN.Certific\
    ate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove39;v02565/EN.C\
    ertificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove19 v028\
    61/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    39;v02662/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove19 v02958/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove39;v02675/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove19 v02958/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove40;v02656/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0000.maskMove19 v03044/EN.Certificate.ReplayGluingRows.Block071.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0000.maskMove39;v05546/EN.Certificate.ReplayGluingRows.Block071.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove54 v06466/EN.Certificate.ReplayGluingRows.Blo\
    ck071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove86 v09624/EN.Certificate.ReplayGluingR\
    ows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove111 v10226/EN.Certificate.Repla\
    yGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove144;v02580/EN.Certifica\
    te.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove19 v02871/EN.Ce\
    rtificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove39;v0549\
    7/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove5\
    4 v06410/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove86 v09619/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove112 v10221/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0001.maskMove145;v05553/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove54 v06473/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove86 v09631/EN.Certificate.ReplayGluingRows.Block071.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove111 v10233/EN.Certificate.ReplayGluingRows.Block071\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove144;v02669/EN.Certificate.ReplayGluingRows.\
    Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove20 v02968/EN.Certificate.ReplayGlui\
    ngRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove39;v05560/EN.Certificate.Rep\
    layGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove54 v06487/EN.Certific\
    ate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove86 v09652/EN.C\
    ertificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove111 v10\
    240/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMov\
    e144;v02690/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove19 v02964/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove40;v05567/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove54 v06494/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove86 v09659/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove111 v10240/EN.Certificate.ReplayGluingRows.Block071.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove146;v01310/EN.Certificate.ReplayGluingRows.Block0\
    71.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove0 v02066/EN.Certificate.ReplayGluingRows.\
    Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove31;v07017/EN.Certificate.ReplayGlui\
    ngRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove55 v09747/EN.Certificate.Rep\
    layGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove87 v08556/EN.Certific\
    ate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove113 v09890/EN.\
    Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove149;v0\
    1294/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve0 v02050/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove31;v07044/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove55 v09747/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove88 v08630/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove113 v09876/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove149;v01352/EN.Certificate.ReplayGluingRows.Block071.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove0 v02129/EN.Certificate.ReplayGluingRows.Block071\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove31;v07057/EN.Certificate.ReplayGluingRows.B\
    lock071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove55 v09754/EN.Certificate.ReplayGluin\
    gRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove87 v08636/EN.Certificate.Repl\
    ayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove113 v09883/EN.Certific\
    ate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove149;v07064/EN.\
    Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove55 v09\
    754/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
    e88 v08582/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove113 v09897/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove149;v07226/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove57 v09869/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove90 v12341/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove115 v12657/EN.Certificate.ReplayGluingRows.Block071.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove150;v07226/EN.Certificate.ReplayGluingRows.Block\
    071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove59 v09806/EN.Certificate.ReplayGluingRow\
    s.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove90 v12341/EN.Certificate.ReplayGl\
    uingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove117 v12593/EN.Certificate.\
    ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove150;v07252/EN.Cert\
    ificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v09862/\
    EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove90 \
    v12378/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move115 v12650/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove150;v07263/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove57 v09897/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove90 v12401/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove115 v12664/EN.Certificate.ReplayGluingRows.Block071.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove151;v07269/EN.Certificate.ReplayGluingRows.Block071.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v09883/EN.Certificate.ReplayGluingRows.Bl\
    ock071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove90 v12383/EN.Certificate.ReplayGluing\
    Rows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove115 v12664/EN.Certificate.Repl\
    ayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove150;v02530/EN.Certific\
    ate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove12 v02697/EN.C\
    ertificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove38;v054\
    71/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    61 v08325/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove92 v09567/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove120 v09939/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove152;v02542/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove14 v02676/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove38"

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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template0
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template0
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template9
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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

end EN.Certificate.ReplayGluingRows.Block071.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block071.Rows000From000

open EN.Certificate.ReplayGluingRows.Block071
    EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 002 starting at column 000. -/
noncomputable def Row002From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;v01430 v02260;v02539 v02751;v02526 v02738;v02539 v02675;v02751 v03076;v02607 v02903;v02696 v\
    03000;v02751 v02979;v02766 v03080;v05609 v06543 v09678 v10259;v02614 v02913;v05532 v06452 v096\
    52 v10240;v05637 v06578 v09692 v10264;v02706 v03010;v05658 v06627 v09720 v10271;v02761 v02985;\
    v05672 v06641 v09725 v10264;v01389 v02182;v07024 v09770 v08563 v09967;v01352 v02129;v07057 v09\
    781 v08636 v09953;v01431 v02261;v07078 v09785 v08650 v09960;v07084 v09774 v08589 v09974;v0723\
    3 v09967 v12365 v12724;v07233 v09841 v12365 v12632;v07263 v09932 v12401 v12696;v07281 v10037 v\
    12440 v12717;v07286 v10016 v12417 v12728;v02546 v02752;v05428 v08267 v09527 v09848;v02535 v027\
    39"

/-- The serialization and relabeling witnesses for row 002 from column 000. -/
noncomputable def Row002From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;v01430/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove0 v02260/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    000.maskMove31;v02539/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0000.maskMove15 v02751/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove38;v02526/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove15 v02738/EN.Certificate.ReplayGluingRows.Block071.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove38;v02539/EN.Certificate.ReplayGluingRows.Block071.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove18 v02675/EN.Certificate.ReplayGluingRows.Block\
    071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove37;v02751/EN.Certificate.ReplayGluingRow\
    s.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove19 v03076/EN.Certificate.ReplayGl\
    uingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove39;v02607/EN.Certificate.R\
    eplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove19 v02903/EN.Certif\
    icate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove39;v02696/EN\
    .Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove20 v0\
    3000/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve39;v02751/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove20 v02979/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove40;v02766/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove19 v03080/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove40;v05609/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove54 v06543/EN.Certificate.ReplayGluingRows.Block071.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove86 v09678/EN.Certificate.ReplayGluingRows.Block071\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove111 v10259/EN.Certificate.ReplayGluingRows.\
    Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove146;v02614/EN.Certificate.ReplayGlu\
    ingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove20 v02913/EN.Certificate.Re\
    playGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove39;v05532/EN.Certifi\
    cate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove54 v06452/EN.\
    Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove86 v09\
    652/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
    e112 v10240/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001\
    .maskMove145;v05637/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove54 v06578/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove86 v09692/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove112 v10264/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0001.maskMove146;v02706/EN.Certificate.ReplayGluingRows.Block071.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove20 v03010/EN.Certificate.ReplayGluingRows.Block\
    071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove39;v05658/EN.Certificate.ReplayGluingRow\
    s.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove54 v06627/EN.Certificate.ReplayGl\
    uingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove86 v09720/EN.Certificate.R\
    eplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove112 v10271/EN.Certi\
    ficate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove147;v02761/\
    EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove20 \
    v02985/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move40;v05672/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove54 v06641/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove86 v09725/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove111 v10264/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove148;v01389/EN.Certificate.ReplayGluingRows.Block071.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove0 v02182/EN.Certificate.ReplayGluingRows.Block071.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove31;v07024/EN.Certificate.ReplayGluingRows.Block\
    071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove55 v09770/EN.Certificate.ReplayGluingRow\
    s.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove87 v08563/EN.Certificate.ReplayGl\
    uingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove113 v09967/EN.Certificate.\
    ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove149;v01352/EN.Cert\
    ificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove1 v02129/E\
    N.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove32;v\
    07057/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove56 v09781/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove88 v08636/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove114 v09953/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove149;v01431/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove0 v02261/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove31;v07078/EN.Certificate.ReplayGluingRows.Block071.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove55 v09785/EN.Certificate.ReplayGluingRows.Block0\
    71.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove89 v08650/EN.Certificate.ReplayGluingRows\
    .Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove113 v09960/EN.Certificate.ReplayGl\
    uingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove149;v07084/EN.Certificate.\
    ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove55 v09774/EN.Certi\
    ficate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove89 v08589/E\
    N.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove113 \
    v09974/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move149;v07233/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    000.maskMove57 v09967/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0000.maskMove90 v12365/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove115 v12724/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove150;v07233/EN.Certificate.ReplayGluingRows.Block071.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0000.maskMove59 v09841/EN.Certificate.ReplayGluingRows.Block071.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove90 v12365/EN.Certificate.ReplayGluingRows.Blo\
    ck071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove117 v12632/EN.Certificate.ReplayGluing\
    Rows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove150;v07263/EN.Certificate.Repl\
    ayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove58 v09932/EN.Certifica\
    te.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove90 v12401/EN.Ce\
    rtificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v126\
    96/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    150;v07281/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove57 v10037/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove90 v12440/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove115 v12717/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove151;v07286/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove57 v10016/EN.Certificate.ReplayGluingRows.Block071.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove90 v12417/EN.Certificate.ReplayGluingRows.Block07\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove115 v12728/EN.Certificate.ReplayGluingRows\
    .Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove151;v02546/EN.Certificate.ReplayGl\
    uingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove16 v02752/EN.Certificate.R\
    eplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove38;v05428/EN.Certif\
    icate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove62 v08267/EN\
    .Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove92 v0\
    9527/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve119 v09848/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove152;v02535/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove15 v02739/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove38"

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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template0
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template9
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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
    v02882;v02718 v03056;v08227 v08712 v10373 v10705;v02739 v03003;v08234 v08663 v10359 v10642;v08\
    239 v08719 v10380 v10712;v02676 v02980;v08260 v08740 v10392 v10691;v02587 v02883;v08246 v0873\
    3 v10387 v10670;v02516 v02775;v05409 v09534 v06256 v09706;v02527 v02702;v05442 v09567 v06284 v\
    09720;v02546 v02757;v05428 v09560 v06277 v09725;v05421 v09541 v06263 v09713;v09508 v12746 v125\
    16 v13004;v09520 v12753 v12528 v13011;v09513 v12759 v12521 v12972;v09527 v12773 v12538 v12991;\
    v09520 v12789 v12528 v13017;v01379 v02152;v04245 v05864 v06298 v08761;v01398 v02184"

/-- The serialization and relabeling witnesses for row 003 from column 000. -/
noncomputable def Row003From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;v01372/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      000.maskMove21 v02149/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Ma\
      skMoves.Part0000.maskMove41;v01388/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0000.maskMove22 v02181/EN.Certificate.ReplayGluingRows.Block071\
      .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove42;v01309/EN.Certificate.ReplayGluing\
      Rows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove22 v02065/EN.Certificate\
      .ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove42;v02717/E\
      N.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
      ve25 v03055/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Pa\
      rt0000.maskMove46;v02738/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0000.maskMove25 v03000/EN.Certificate.ReplayGluingRows.Block071.SharedRow\
      sb657caa4c1b7.MaskMoves.Part0000.maskMove45;v02675/EN.Certificate.ReplayGluingRows.Block\
      071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove26 v02979/EN.Certificate.ReplayGlu\
      ingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove46;v02586/EN.Certific\
      ate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove25 v0288\
      2/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mas\
      kMove46;v02718/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0000.maskMove25 v03056/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c\
      1b7.MaskMoves.Part0000.maskMove46;v08227/EN.Certificate.ReplayGluingRows.Block071.Shared\
      Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove63 v08712/EN.Certificate.ReplayGluingRows.Bl\
      ock071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove93 v10373/EN.Certificate.Replay\
      GluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove121 v10705/EN.Cert\
      ificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove153;\
      v02739/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      0.maskMove25 v03003/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mask\
      Moves.Part0000.maskMove45;v08234/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0000.maskMove63 v08663/EN.Certificate.ReplayGluingRows.Block071.S\
      haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove93 v10359/EN.Certificate.ReplayGluingRo\
      ws.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove121 v10642/EN.Certificate.\
      ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove153;v08239/E\
      N.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
      ve63 v08719/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Pa\
      rt0000.maskMove93 v10380/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0000.maskMove121 v10712/EN.Certificate.ReplayGluingRows.Block071.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0001.maskMove153;v02676/EN.Certificate.ReplayGluingRows.Blo\
      ck071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove26 v02980/EN.Certificate.ReplayG\
      luingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove46;v08260/EN.Certif\
      icate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove63 v08\
      740/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
      askMove93 v10392/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMov\
      es.Part0000.maskMove121 v10691/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0001.maskMove153;v02587/EN.Certificate.ReplayGluingRows.Block071.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove25 v02883/EN.Certificate.ReplayGluingRow\
      s.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove46;v08246/EN.Certificate.Re\
      playGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove63 v08733/EN.C\
      ertificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove9\
      3 v10387/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      000.maskMove122 v10670/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.M\
      askMoves.Part0001.maskMove153;v02516/EN.Certificate.ReplayGluingRows.Block071.SharedRows\
      b657caa4c1b7.MaskMoves.Part0000.maskMove2 v02775/EN.Certificate.ReplayGluingRows.Block07\
      1.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove33;v05409/EN.Certificate.ReplayGluin\
      gRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove67 v09534/EN.Certificat\
      e.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove97 v06256/\
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
      ove124 v09706/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.\
      Part0001.maskMove156;v02527/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c\
      1b7.MaskMoves.Part0000.maskMove3 v02702/EN.Certificate.ReplayGluingRows.Block071.SharedR\
      owsb657caa4c1b7.MaskMoves.Part0000.maskMove34;v05442/EN.Certificate.ReplayGluingRows.Blo\
      ck071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove67 v09567/EN.Certificate.ReplayG\
      luingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove97 v06284/EN.Certif\
      icate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove124 v0\
      9720/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
      maskMove156;v02546/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskM\
      oves.Part0000.maskMove5 v02757/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0000.maskMove34;v05428/EN.Certificate.ReplayGluingRows.Block071.Sha\
      redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove67 v09560/EN.Certificate.ReplayGluingRows\
      .Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove97 v06277/EN.Certificate.Rep\
      layGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove124 v09725/EN.C\
      ertificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove1\
      56;v05421/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part\
      0000.maskMove67 v09541/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.M\
      askMoves.Part0000.maskMove97 v06263/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb\
      657caa4c1b7.MaskMoves.Part0000.maskMove124 v09713/EN.Certificate.ReplayGluingRows.Block0\
      71.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove156;v09508/EN.Certificate.ReplayGlu\
      ingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove72 v12746/EN.Certific\
      ate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove99 v1251\
      6/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mas\
      kMove126 v13004/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMove\
      s.Part0001.maskMove159;v09520/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa\
      4c1b7.MaskMoves.Part0000.maskMove71 v12753/EN.Certificate.ReplayGluingRows.Block071.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove99 v12528/EN.Certificate.ReplayGluingRows.\
      Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove126 v13011/EN.Certificate.Rep\
      layGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove159;v09513/EN.C\
      ertificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove7\
      1 v12759/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      000.maskMove99 v12521/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Ma\
      skMoves.Part0000.maskMove126 v12972/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb\
      657caa4c1b7.MaskMoves.Part0001.maskMove159;v09527/EN.Certificate.ReplayGluingRows.Block0\
      71.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove72 v12773/EN.Certificate.ReplayGlui\
      ngRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove99 v12538/EN.Certifica\
      te.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove127 v1299\
      1/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mas\
      kMove159;v09520/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMove\
      s.Part0000.maskMove72 v12789/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0000.maskMove99 v12528/EN.Certificate.ReplayGluingRows.Block071.Share\
      dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove127 v13017/EN.Certificate.ReplayGluingRows.\
      Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove159;v01379/EN.Certificate.Rep\
      layGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove21 v02152/EN.Ce\
      rtificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove41\
      \x3bv04245/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0000.maskMove75 v05864/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.\
      MaskMoves.Part0000.maskMove106 v06298/EN.Certificate.ReplayGluingRows.Block071.SharedRow\
      sb657caa4c1b7.MaskMoves.Part0001.maskMove132 v08761/EN.Certificate.ReplayGluingRows.Bloc\
      k071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove163;v01398/EN.Certificate.ReplayG\
      luingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove22 v02184/EN.Certif\
      icate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove42"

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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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

end EN.Certificate.ReplayGluingRows.Block071.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block071.Rows000From000

open EN.Certificate.ReplayGluingRows.Block071
    EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 004 starting at column 000. -/
noncomputable def Row004From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;v01430 v02260;v01351 v02128;v02751 v03076;v02751 v02979;v02696 v03000;v02607 v02903;v0275\
    2 v03077;v08267 v08754 v10326 v10607;v02752 v02982;v08267 v08705 v10319 v10586;v08291 v08796 v\
    10333 v10614;v02697 v03001;v08325 v08880 v10347 v10600;v02608 v02904;v08308 v08859 v10340 v105\
    93;v02542 v02754;v05435 v09548 v06291 v09678;v02540 v02681;v05485 v09560 v06389 v09692;v02530 \
    v02741;v05471 v09567 v06375 v09699;v05459 v09553 v06326 v09685;v09527 v12766 v12538 v12947;v09\
    586 v12766 v12578 v12947;v09560 v12802 v12559 v12935;v09607 v12806 v12573 v12941;v09593 v1281\
    2 v12582 v12954;v01398 v02184;v04238 v05850 v06305 v08768;v01437 v02263"

/-- The serialization and relabeling witnesses for row 004 from column 000. -/
noncomputable def Row004From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;v01430/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove21 v02260/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove41;v01351/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove22 v02128/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove42;v02751/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove25 v03076/EN.Certificate.ReplayGluingRows.Block071.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove46;v02751/EN.Certificate.ReplayGluingRows.Block071.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove26 v02979/EN.Certificate.ReplayGluingRows.Bl\
    ock071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove45;v02696/EN.Certificate.ReplayGluing\
    Rows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove26 v03000/EN.Certificate.Repla\
    yGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove46;v02607/EN.Certificat\
    e.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove25 v02903/EN.Cer\
    tificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove46;v02752\
    /EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove2\
    5 v03077/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove46;v08267/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove63 v08754/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove93 v10326/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove121 v10607/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove153;v02752/EN.Certificate.ReplayGluingRows.Block071.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove26 v02982/EN.Certificate.ReplayGluingRows.Block071.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove45;v08267/EN.Certificate.ReplayGluingRows.Bl\
    ock071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove64 v08705/EN.Certificate.ReplayGluing\
    Rows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove93 v10319/EN.Certificate.Repla\
    yGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove121 v10586/EN.Certifica\
    te.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove153;v08291/EN.C\
    ertificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove63 v087\
    96/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    93 v10333/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove121 v10614/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0001.maskMove153;v02697/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove26 v03001/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove46;v08325/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove64 v08880/EN.Certificate.ReplayGluingRows.Block071.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove93 v10347/EN.Certificate.ReplayGluingRows.Block071\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove121 v10600/EN.Certificate.ReplayGluingRows.\
    Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove153;v02608/EN.Certificate.ReplayGlu\
    ingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove25 v02904/EN.Certificate.Re\
    playGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove46;v08308/EN.Certifi\
    cate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove63 v08859/EN.\
    Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove93 v10\
    340/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
    e121 v10593/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001\
    .maskMove153;v02542/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove2 v02754/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove33;v05435/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove67 v09548/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove97 v06291/EN.Certificate.ReplayGluingRows.Block071.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove124 v09678/EN.Certificate.ReplayGluingRows.Block07\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove156;v02540/EN.Certificate.ReplayGluingRows\
    .Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove3 v02681/EN.Certificate.ReplayGlui\
    ngRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove34;v05485/EN.Certificate.Rep\
    layGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove67 v09560/EN.Certific\
    ate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove96 v06389/EN.C\
    ertificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove124 v09\
    692/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMov\
    e156;v02530/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove4 v02741/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove33;v05471/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove67 v09567/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove96 v06375/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove124 v09699/EN.Certificate.ReplayGluingRows.Block071.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove156;v05459/EN.Certificate.ReplayGluingRows.Block07\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove67 v09553/EN.Certificate.ReplayGluingRows.\
    Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove96 v06326/EN.Certificate.ReplayGlui\
    ngRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove124 v09685/EN.Certificate.Re\
    playGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove156;v09527/EN.Certif\
    icate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove71 v12766/EN\
    .Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove99 v1\
    2538/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve126 v12947/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove159;v09586/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove71 v12766/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove100 v12578/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove126 v12947/EN.Certificate.ReplayGluingRows.Block071.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0001.maskMove160;v09560/EN.Certificate.ReplayGluingRows.Block071.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove71 v12802/EN.Certificate.ReplayGluingRows.Blo\
    ck071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove99 v12559/EN.Certificate.ReplayGluingR\
    ows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove129 v12935/EN.Certificate.Repla\
    yGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove159;v09607/EN.Certifica\
    te.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove72 v12806/EN.Ce\
    rtificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove101 v125\
    73/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    128 v12941/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove159;v09593/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove72 v12812/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove101 v12582/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove127 v12954/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0001.maskMove159;v01398/EN.Certificate.ReplayGluingRows.Block071.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove21 v02184/EN.Certificate.ReplayGluingRows.Block\
    071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove41;v04238/EN.Certificate.ReplayGluingRow\
    s.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove74 v05850/EN.Certificate.ReplayGl\
    uingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove105 v06305/EN.Certificate.\
    ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove132 v08768/EN.Cert\
    ificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove163;v01437\
    /EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove2\
    1 v02263/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove41"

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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
    ";;;;;v01293 v02049;v02641 v03034;v02675 v02958;v02662 v02958;v02565 v02861;v02642 v03035;\
      v08253 v08747 v10293 v10516;v02676 v02961;v08260 v08698 v10288 v10495;v08284 v08789 v103\
      00 v10523;v02663 v02959;v08320 v08873 v10300 v10509;v02566 v02862;v08301 v08852 v10293 v\
      10502;v02535 v02699;v05416 v09513 v06214 v09638;v02542 v02665;v05435 v09527 v06242 v0965\
      2;v02546 v02678;v05428 v09527 v06235 v09659;v05421 v09520 v06221 v09645;v09513 v12780 v1\
      2521 v12908;v09553 v12785 v12559 v12915;v09548 v12766 v12556 v12894;v09560 v12773 v1255\
      9 v12901;v09541 v12789 v12549 v12922;v01319 v02068;v04222 v05834 v06221 v08670;v01361 v0\
      2131"

/-- The serialization and relabeling witnesses for row 005 from column 000. -/
noncomputable def Row005From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;v01293/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove21 v02049/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove41;v02641/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove25 v03034/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove46;v02675/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove25 v02958/EN.Certificate.ReplayGluingRows.Block071.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove45;v02662/EN.Certificate.ReplayGluingRows.Block071\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove25 v02958/EN.Certificate.ReplayGluingRows.B\
    lock071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove46;v02565/EN.Certificate.ReplayGluin\
    gRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove25 v02861/EN.Certificate.Repl\
    ayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove46;v02642/EN.Certifica\
    te.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove25 v03035/EN.Ce\
    rtificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove46;v0825\
    3/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove6\
    3 v08747/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove93 v10293/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove121 v10516/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0001.maskMove153;v02676/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove25 v02961/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove45;v08260/EN.Certificate.ReplayGluingRows.Block071.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove64 v08698/EN.Certificate.ReplayGluingRows.Block071.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove93 v10288/EN.Certificate.ReplayGluingRows.Bl\
    ock071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove122 v10495/EN.Certificate.ReplayGluin\
    gRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove153;v08284/EN.Certificate.Rep\
    layGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove63 v08789/EN.Certific\
    ate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove93 v10300/EN.C\
    ertificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove121 v10\
    523/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMov\
    e153;v02663/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove25 v02959/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove46;v08320/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove63 v08873/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove93 v10300/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove122 v10509/EN.Certificate.ReplayGluingRows.Block071.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove153;v02566/EN.Certificate.ReplayGluingRows.Block0\
    71.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove25 v02862/EN.Certificate.ReplayGluingRows\
    .Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove46;v08301/EN.Certificate.ReplayGlu\
    ingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove63 v08852/EN.Certificate.Re\
    playGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove93 v10293/EN.Certifi\
    cate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove122 v10502/EN\
    .Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove153;v\
    02535/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove7 v02699/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove33;v05416/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove67 v09513/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove97 v06214/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove124 v09638/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove156;v02542/EN.Certificate.ReplayGluingRows.Block071.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove6 v02665/EN.Certificate.ReplayGluingRows.Block07\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove33;v05435/EN.Certificate.ReplayGluingRows.\
    Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove68 v09527/EN.Certificate.ReplayGlui\
    ngRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove96 v06242/EN.Certificate.Rep\
    layGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove124 v09652/EN.Certifi\
    cate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove156;v02546/EN\
    .Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove8 v02\
    678/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
    e33;v05428/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove68 v09527/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove97 v06235/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove124 v09659/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove156;v05421/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove68 v09520/EN.Certificate.ReplayGluingRows.Block071.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove97 v06221/EN.Certificate.ReplayGluingRows.Block07\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove124 v09645/EN.Certificate.ReplayGluingRows\
    .Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove156;v09513/EN.Certificate.ReplayGl\
    uingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove72 v12780/EN.Certificate.R\
    eplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove99 v12521/EN.Certif\
    icate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove127 v12908/E\
    N.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove159;\
    v09553/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move72 v12785/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove100 v12559/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0000.maskMove127 v12915/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0001.maskMove159;v09548/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0000.maskMove72 v12766/EN.Certificate.ReplayGluingRows.Block071.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0000.maskMove101 v12556/EN.Certificate.ReplayGluingRows.Block071.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove126 v12894/EN.Certificate.ReplayGluingRows.B\
    lock071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove159;v09560/EN.Certificate.ReplayGlui\
    ngRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove72 v12773/EN.Certificate.Rep\
    layGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove101 v12559/EN.Certifi\
    cate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove128 v12901/EN\
    .Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove159;v\
    09541/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove72 v12789/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove101 v12549/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove127 v12922/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove159;v01319/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove21 v02068/EN.Certificate.ReplayGluingRows.Block071.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove41;v04222/EN.Certificate.ReplayGluingRows.Block071.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove75 v05834/EN.Certificate.ReplayGluingRows.Bloc\
    k071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove106 v06221/EN.Certificate.ReplayGluingR\
    ows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove132 v08670/EN.Certificate.Repla\
    yGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove163;v01361/EN.Certifica\
    te.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove21 v02131/EN.Ce\
    rtificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove41"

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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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

end EN.Certificate.ReplayGluingRows.Block071.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block071.Rows000From000

open EN.Certificate.ReplayGluingRows.Block071
    EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 006 starting at column 000. -/
noncomputable def Row006From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;v03262 v03508;v03197 v03443;v03246 v03492;v03197 v03443;v03265 v03511;v08392 v08970 v106\
    56 v10891;v03203 v03449;v08350 v08921 v10628 v10877;v08398 v08976 v10663 v10898;v03249 v03495;\
    v08411 v08995 v10677 v10910;v03200 v03446;v08404 v08988 v10670 v10905;v02718 v03056;v08227 v09\
    981 v08712 v10178;v02642 v03035;v08253 v09995 v08747 v10192;v02752 v03077;v08267 v10002 v0875\
    4 v10197;v08239 v09988 v08719 v10185;v09799 v13055 v12586 v13363;v09820 v13062 v12607 v13370;v\
    09813 v13068 v12600 v13331;v09848 v13082 v12639 v13350;v09834 v13098 v12621 v13376;v02723 v030\
    58;v06361 v08901 v09732 v10204;v02757 v03077"

/-- The serialization and relabeling witnesses for row 006 from column 000. -/
noncomputable def Row006From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;v03262/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove27 v03508/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove47;v03197/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove28 v03443/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove48;v03246/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove28 v03492/EN.Certificate.ReplayGluingRows.Block071.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove48;v03197/EN.Certificate.ReplayGluingRows.Block07\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove30 v03443/EN.Certificate.ReplayGluingRows.\
    Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove50;v03265/EN.Certificate.ReplayGlui\
    ngRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove29 v03511/EN.Certificate.Rep\
    layGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove49;v08392/EN.Certific\
    ate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove65 v08970/EN.C\
    ertificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove94 v106\
    56/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    123 v10891/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove154;v03203/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove28 v03449/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove48;v08350/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove66 v08921/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove95 v10628/EN.Certificate.ReplayGluingRows.Block071.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove123 v10877/EN.Certificate.ReplayGluingRows.Block07\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove154;v08398/EN.Certificate.ReplayGluingRows\
    .Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove65 v08976/EN.Certificate.ReplayGlu\
    ingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove94 v10663/EN.Certificate.Re\
    playGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove123 v10898/EN.Certif\
    icate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove154;v03249/E\
    N.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove30 v\
    03495/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove50;v08411/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove66 v08995/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove95 v10677/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove123 v10910/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove154;v03200/EN.Certificate.ReplayGluingRows.Block071.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove30 v03446/EN.Certificate.ReplayGluingRows.Block071.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove50;v08404/EN.Certificate.ReplayGluingRows.Block\
    071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove66 v08988/EN.Certificate.ReplayGluingRow\
    s.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove95 v10670/EN.Certificate.ReplayGl\
    uingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove123 v10905/EN.Certificate.\
    ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove155;v02718/EN.Cert\
    ificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove9 v03056/E\
    N.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove35;v\
    08227/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove69 v09981/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove98 v08712/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove125 v10178/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove157;v02642/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove9 v03035/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove35;v08253/EN.Certificate.ReplayGluingRows.Block071.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove69 v09995/EN.Certificate.ReplayGluingRows.Block0\
    71.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove98 v08747/EN.Certificate.ReplayGluingRows\
    .Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove125 v10192/EN.Certificate.ReplayGl\
    uingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove157;v02752/EN.Certificate.\
    ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove9 v03077/EN.Certif\
    icate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove35;v08267/EN\
    .Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove69 v1\
    0002/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve98 v08754/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove125 v10197/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove157;v08239/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove69 v09988/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove98 v08719/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove125 v10185/EN.Certificate.ReplayGluingRows.Block071.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove157;v09799/EN.Certificate.ReplayGluingRows.Bloc\
    k071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove73 v13055/EN.Certificate.ReplayGluingRo\
    ws.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove102 v12586/EN.Certificate.Replay\
    GluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove130 v13363/EN.Certificat\
    e.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove161;v09820/EN.Ce\
    rtificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove73 v1306\
    2/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove1\
    02 v12607/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove130 v13370/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0001.maskMove161;v09813/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove73 v13068/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove102 v12600/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove130 v13331/EN.Certificate.ReplayGluingRows.Block071.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove161;v09848/EN.Certificate.ReplayGluingRows.Block\
    071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove73 v13082/EN.Certificate.ReplayGluingRow\
    s.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove102 v12639/EN.Certificate.ReplayG\
    luingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove130 v13350/EN.Certificate\
    .ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove161;v09834/EN.Cer\
    tificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove73 v13098\
    /EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove10\
    2 v12621/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove130 v13376/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove161;v02723/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove23 v03058/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove44;v06361/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove76 v08901/EN.Certificate.ReplayGluingRows.Block071.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove107 v09732/EN.Certificate.ReplayGluingRows.Block071\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove134 v10204/EN.Certificate.ReplayGluingRows.\
    Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove165;v02757/EN.Certificate.ReplayGlu\
    ingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove23 v03077/EN.Certificate.Re\
    playGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove43"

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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
    ";;;;;;;v03147 v03393;v03176 v03422;v03163 v03409;v03203 v03449;v08350 v08921 v10446 v10766;v03\
    153 v03399;v08344 v08915 v10439 v10759;v08357 v08928 v10453 v10773;v03182 v03428;v08385 v0896\
    3 v10467 v10787;v03166 v03412;v08378 v08956 v10460 v10780;v02587 v02883;v08246 v09876 v08733 v\
    10124;v02566 v02862;v08301 v09890 v08852 v10124;v02608 v02904;v08308 v09897 v08859 v10131;v082\
    79 v09883 v08775 v10131;v09806 v13034 v12593 v13220;v09869 v13034 v12657 v13220;v09862 v13041 \
    v12650 v13208;v09897 v13047 v12664 v13214;v09883 v13051 v12664 v13227;v02741 v03001;v06375 v08\
    880 v09699 v10171;v02754 v02980"

/-- The serialization and relabeling witnesses for row 007 from column 000. -/
noncomputable def Row007From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;v03147/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove27 v03393/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove47;v03176/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove27 v03422/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove47;v03163/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove27 v03409/EN.Certificate.ReplayGluingRows.Block071.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove47;v03203/EN.Certificate.ReplayGluingRows.Block0\
    71.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove27 v03449/EN.Certificate.ReplayGluingRows\
    .Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove47;v08350/EN.Certificate.ReplayGlu\
    ingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove65 v08921/EN.Certificate.Re\
    playGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove94 v10446/EN.Certifi\
    cate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove123 v10766/EN\
    .Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove154;v\
    03153/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove27 v03399/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove47;v08344/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove65 v08915/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove94 v10439/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove123 v10759/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0001.maskMove154;v08357/EN.Certificate.ReplayGluingRows.Block071.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove65 v08928/EN.Certificate.ReplayGluingRows.Block\
    071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove94 v10453/EN.Certificate.ReplayGluingRow\
    s.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove123 v10773/EN.Certificate.ReplayG\
    luingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove154;v03182/EN.Certificate\
    .ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove27 v03428/EN.Cert\
    ificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove47;v08385/\
    EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove65 \
    v08963/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move94 v10467/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove123 v10787/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0001.maskMove154;v03166/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove30 v03412/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove50;v08378/EN.Certificate.ReplayGluingRows.Block071.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove65 v08956/EN.Certificate.ReplayGluingRows.Block071.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove94 v10460/EN.Certificate.ReplayGluingRows.Bloc\
    k071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove123 v10780/EN.Certificate.ReplayGluingR\
    ows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove154;v02587/EN.Certificate.Repla\
    yGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove9 v02883/EN.Certificate\
    .ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove35;v08246/EN.Cert\
    ificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove69 v09876/\
    EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove98 \
    v08733/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move125 v10124/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove157;v02566/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove9 v02862/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove35;v08301/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove69 v09890/EN.Certificate.ReplayGluingRows.Block071.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove98 v08852/EN.Certificate.ReplayGluingRows.Block071.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove125 v10124/EN.Certificate.ReplayGluingRows.Bloc\
    k071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove158;v02608/EN.Certificate.ReplayGluingR\
    ows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove10 v02904/EN.Certificate.Replay\
    GluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove35;v08308/EN.Certificate\
    .ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove70 v09897/EN.Cert\
    ificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove98 v08859/\
    EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove12\
    5 v10131/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove158;v08279/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove70 v09883/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove98 v08775/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove125 v10131/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove157;v09806/EN.Certificate.ReplayGluingRows.Block071.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove73 v13034/EN.Certificate.ReplayGluingRows.Block071\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove102 v12593/EN.Certificate.ReplayGluingRows.\
    Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove130 v13220/EN.Certificate.ReplayGlu\
    ingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove161;v09869/EN.Certificate.R\
    eplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove73 v13034/EN.Certif\
    icate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove103 v12657/E\
    N.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove130 \
    v13220/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move162;v09862/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    000.maskMove73 v13041/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0000.maskMove102 v12650/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0001.maskMove130 v13208/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove161;v09897/EN.Certificate.ReplayGluingRows.Block071.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove73 v13047/EN.Certificate.ReplayGluingRows.Block071.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove102 v12664/EN.Certificate.ReplayGluingRows.B\
    lock071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove131 v13214/EN.Certificate.ReplayGlui\
    ngRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove161;v09883/EN.Certificate.Re\
    playGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove73 v13051/EN.Certifi\
    cate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove102 v12664/EN\
    .Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove130 v\
    13227/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
    ove161;v02741/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove24 v03001/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove43;v06375/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove76 v08880/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove107 v09699/EN.Certificate.ReplayGluingRows.Block071.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove133 v10171/EN.Certificate.ReplayGluingRows.Block071.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove164;v02754/EN.Certificate.ReplayGluingRows.Blo\
    ck071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove24 v02980/EN.Certificate.ReplayGluingR\
    ows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove43"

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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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

end EN.Certificate.ReplayGluingRows.Block071.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block071.Rows008From000

open EN.Certificate.ReplayGluingRows.Block071
    EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 008 starting at column 000. -/
noncomputable def Row008From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;v03234 v03480;v03176 v03422;v03249 v03495;v08411 v08995 v10551 v10844;v03182 v03428;v0\
    8385 v08963 v10544 v10837;v08431 v09021 v10558 v10851;v03237 v03483;v08472 v09082 v10572 v1086\
    5;v03179 v03425;v08458 v09068 v10565 v10858;v02676 v02980;v08260 v09918 v08740 v10150;v02663 v\
    02959;v08320 v09932 v08873 v10164;v02697 v03001;v08325 v09939 v08880 v10171;v08284 v09925 v087\
    82 v10157;v09841 v13075 v12632 v13306;v09967 v13075 v12724 v13306;v09932 v13111 v12696 v13294;\
    v10037 v13115 v12717 v13300;v10016 v13121 v12728 v13313;v02678 v02982;v06235 v08705 v09659 v10\
    105;v02699 v03003"

/-- The serialization and relabeling witnesses for row 008 from column 000. -/
noncomputable def Row008From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;v03234/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    000.maskMove27 v03480/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0000.maskMove47;v03176/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove30 v03422/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove50;v03249/EN.Certificate.ReplayGluingRows.Block071.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove29 v03495/EN.Certificate.ReplayGluingRows.Block071.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove49;v08411/EN.Certificate.ReplayGluingRows.Block\
    071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove65 v08995/EN.Certificate.ReplayGluingRow\
    s.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove94 v10551/EN.Certificate.ReplayGl\
    uingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove123 v10844/EN.Certificate.\
    ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove154;v03182/EN.Cert\
    ificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove28 v03428/\
    EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove48;\
    v08385/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move66 v08963/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove95 v10544/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove123 v10837/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove154;v08431/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove65 v09021/EN.Certificate.ReplayGluingRows.Block071.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove94 v10558/EN.Certificate.ReplayGluingRows.Block071.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove123 v10851/EN.Certificate.ReplayGluingRows.Blo\
    ck071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove154;v03237/EN.Certificate.ReplayGluing\
    Rows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove29 v03483/EN.Certificate.Repla\
    yGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove49;v08472/EN.Certificat\
    e.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove65 v09082/EN.Cer\
    tificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove94 v10572\
    /EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove12\
    3 v10865/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove154;v03179/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove30 v03425/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove50;v08458/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove66 v09068/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0000.maskMove95 v10565/EN.Certificate.ReplayGluingRows.Block071.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0000.maskMove123 v10858/EN.Certificate.ReplayGluingRows.Block071.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove154;v02676/EN.Certificate.ReplayGluingRows.B\
    lock071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove10 v02980/EN.Certificate.ReplayGluin\
    gRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove35;v08260/EN.Certificate.Repl\
    ayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove69 v09918/EN.Certifica\
    te.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove98 v08740/EN.Ce\
    rtificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove125 v101\
    50/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    157;v02663/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove10 v02959/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove35;v08320/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove70 v09932/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove98 v08873/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove125 v10164/EN.Certificate.ReplayGluingRows.Block071.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove157;v02697/EN.Certificate.ReplayGluingRows.Block07\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove10 v03001/EN.Certificate.ReplayGluingRows.\
    Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove35;v08325/EN.Certificate.ReplayGlui\
    ngRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove70 v09939/EN.Certificate.Rep\
    layGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove98 v08880/EN.Certific\
    ate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove125 v10171/EN.\
    Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove157;v0\
    8284/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve70 v09925/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove98 v08782/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove125 v10157/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove157;v09841/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove73 v13075/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove102 v12632/EN.Certificate.ReplayGluingRows.Block071.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove130 v13306/EN.Certificate.ReplayGluingRows.Bloc\
    k071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove161;v09967/EN.Certificate.ReplayGluingR\
    ows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove73 v13075/EN.Certificate.Replay\
    GluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove103 v12724/EN.Certificat\
    e.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove130 v13306/EN.Ce\
    rtificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove162;v099\
    32/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    73 v13111/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove102 v12696/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0001.maskMove130 v13294/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0001.maskMove161;v10037/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove73 v13115/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove104 v12717/EN.Certificate.ReplayGluingRows.Block071.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove131 v13300/EN.Certificate.ReplayGluingRows.Block\
    071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove161;v10016/EN.Certificate.ReplayGluingRo\
    ws.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove73 v13121/EN.Certificate.ReplayG\
    luingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove104 v12728/EN.Certificate\
    .ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove131 v13313/EN.Cer\
    tificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove161;v0267\
    8/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove2\
    4 v02982/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove44;v06235/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove76 v08705/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove107 v09659/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove133 v10105/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove164;v02699/EN.Certificate.ReplayGluingRows.Block071.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove24 v03003/EN.Certificate.ReplayGluingRows.Block071\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove44"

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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
    ";;;;;;;;;v03147 v03393;v03200 v03446;v08404 v08988 v10502 v10811;v03166 v03412;v08378 v08956 v\
    10495 v10806;v08424 v09014 v10509 v10818;v03179 v03425;v08458 v09068 v10523 v10818;v03150 v033\
    96;v08452 v09062 v10516 v10811;v02739 v03003;v08234 v09827 v08663 v10084;v02676 v02961;v08260 \
    v09841 v08698 v10098;v02752 v02982;v08267 v09848 v08705 v10105;v08239 v09834 v08670 v10091;v09\
    827 v13089 v12614 v13267;v09953 v13094 v12696 v13274;v09918 v13075 v12685 v13253;v10002 v1308\
    2 v12689 v13260;v09988 v13098 v12703 v13281;v02592 v02885;v06340 v08831 v09645 v10091;v02610 v\
    02906"

/-- The serialization and relabeling witnesses for row 009 from column 000. -/
noncomputable def Row009From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;v03147/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove29 v03393/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove49;v03200/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove29 v03446/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove49;v08404/EN.Certificate.ReplayGluingRows.Block071.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove65 v08988/EN.Certificate.ReplayGluingRows.Block071.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove94 v10502/EN.Certificate.ReplayGluingRows.Bloc\
    k071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove123 v10811/EN.Certificate.ReplayGluingR\
    ows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove154;v03166/EN.Certificate.Repla\
    yGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove29 v03412/EN.Certificat\
    e.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove49;v08378/EN.Cer\
    tificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove66 v08956\
    /EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove9\
    5 v10495/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove123 v10806/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove155;v08424/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove65 v09014/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove94 v10509/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove123 v10818/EN.Certificate.ReplayGluingRows.Block071.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove154;v03179/EN.Certificate.ReplayGluingRows.Block07\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove29 v03425/EN.Certificate.ReplayGluingRows.\
    Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove49;v08458/EN.Certificate.ReplayGlui\
    ngRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove65 v09068/EN.Certificate.Rep\
    layGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove94 v10523/EN.Certific\
    ate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove123 v10818/EN.\
    Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove155;v0\
    3150/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve29 v03396/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove49;v08452/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove65 v09062/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove94 v10516/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove123 v10811/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove155;v02739/EN.Certificate.ReplayGluingRows.Block071.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove10 v03003/EN.Certificate.ReplayGluingRows.Block0\
    71.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove36;v08234/EN.Certificate.ReplayGluingRows\
    .Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove70 v09827/EN.Certificate.ReplayGlu\
    ingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove98 v08663/EN.Certificate.Re\
    playGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove125 v10084/EN.Certif\
    icate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove157;v02676/E\
    N.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove9 v0\
    2961/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve36;v08260/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove70 v09841/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove98 v08698/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove125 v10098/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0001.maskMove157;v02752/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove10 v02982/EN.Certificate.ReplayGluingRows.Block071.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove36;v08267/EN.Certificate.ReplayGluingRows.Block0\
    71.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove70 v09848/EN.Certificate.ReplayGluingRows\
    .Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove98 v08705/EN.Certificate.ReplayGlu\
    ingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove125 v10105/EN.Certificate.R\
    eplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove157;v08239/EN.Certi\
    ficate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove70 v09834/E\
    N.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove98 v\
    08670/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove125 v10091/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove157;v09827/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0000.maskMove73 v13089/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove102 v12614/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove130 v13267/EN.Certificate.ReplayGluingRows.Block071.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove161;v09953/EN.Certificate.ReplayGluingRows.Block071.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove73 v13094/EN.Certificate.ReplayGluingRows.Bl\
    ock071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove103 v12696/EN.Certificate.ReplayGluin\
    gRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove131 v13274/EN.Certificate.Rep\
    layGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove161;v09918/EN.Certifi\
    cate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove73 v13075/EN.\
    Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove104 v1\
    2685/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve130 v13253/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove161;v10002/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove73 v13082/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove104 v12689/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove131 v13260/EN.Certificate.ReplayGluingRows.Block071.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0001.maskMove161;v09988/EN.Certificate.ReplayGluingRows.Block071.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove73 v13098/EN.Certificate.ReplayGluingRows.Blo\
    ck071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove104 v12703/EN.Certificate.ReplayGluing\
    Rows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove131 v13281/EN.Certificate.Repl\
    ayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove161;v02592/EN.Certific\
    ate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove23 v02885/EN.C\
    ertificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove44;v063\
    40/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    76 v08831/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove107 v09645/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0001.maskMove134 v10091/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0001.maskMove165;v02610/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove24 v02906/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove44"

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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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

end EN.Certificate.ReplayGluingRows.Block071.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block071.Rows008From000

open EN.Certificate.ReplayGluingRows.Block071
    EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 010 starting at column 000. -/
noncomputable def Row010From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;v03267 v03513;v08397 v08975 v10661 v10896;v03206 v03452;v08356 v08927 v10633 v10882;\
    v08403 v08981 v10668 v10903;v03251 v03497;v08417 v09001 v10682 v10915;v03202 v03448;v08410 v08\
    994 v10675 v10908;v02733 v03066;v08232 v09984 v08715 v10181;v02657 v03045;v08258 v09998 v0875\
    0 v10194;v02767 v03082;v08272 v10005 v08757 v10200;v08244 v09991 v08722 v10188;v09805 v13061 v\
    12592 v13367;v09826 v13067 v12613 v13373;v09819 v13074 v12606 v13335;v09854 v13088 v12645 v133\
    54;v09840 v13104 v12627 v13380;v02724 v03059;v06364 v08903 v09733 v10205;v02758 v03079"

/-- The serialization and relabeling witnesses for row 010 from column 000. -/
noncomputable def Row010From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;v03267/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove29 v03513/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove49;v08397/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove65 v08975/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0000.maskMove94 v10661/EN.Certificate.ReplayGluingRows.Block071.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0000.maskMove123 v10896/EN.Certificate.ReplayGluingRows.Block071.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove154;v03206/EN.Certificate.ReplayGluingRows.B\
    lock071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove28 v03452/EN.Certificate.ReplayGluin\
    gRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove48;v08356/EN.Certificate.Repl\
    ayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove66 v08927/EN.Certifica\
    te.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove95 v10633/EN.Ce\
    rtificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove123 v108\
    82/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    154;v08403/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove65 v08981/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove94 v10668/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove123 v10903/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove154;v03251/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove30 v03497/EN.Certificate.ReplayGluingRows.Block071.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove50;v08417/EN.Certificate.ReplayGluingRows.Block07\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove66 v09001/EN.Certificate.ReplayGluingRows.\
    Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove95 v10682/EN.Certificate.ReplayGlui\
    ngRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove123 v10915/EN.Certificate.Re\
    playGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove154;v03202/EN.Certif\
    icate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove30 v03448/EN\
    .Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove50;v0\
    8410/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve66 v08994/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove95 v10675/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove123 v10908/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove155;v02733/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove9 v03066/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove35;v08232/EN.Certificate.ReplayGluingRows.Block071.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove69 v09984/EN.Certificate.ReplayGluingRows.Block07\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove98 v08715/EN.Certificate.ReplayGluingRows.\
    Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove125 v10181/EN.Certificate.ReplayGlu\
    ingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove157;v02657/EN.Certificate.R\
    eplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove9 v03045/EN.Certifi\
    cate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove35;v08258/EN.\
    Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove69 v09\
    998/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
    e98 v08750/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove125 v10194/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove157;v02767/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove9 v03082/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove36;v08272/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove69 v10005/EN.Certificate.ReplayGluingRows.Block071.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove98 v08757/EN.Certificate.ReplayGluingRows.Block071\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove125 v10200/EN.Certificate.ReplayGluingRows.\
    Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove157;v08244/EN.Certificate.ReplayGlu\
    ingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove69 v09991/EN.Certificate.Re\
    playGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove98 v08722/EN.Certifi\
    cate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove125 v10188/EN\
    .Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove157;v\
    09805/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove73 v13061/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove102 v12592/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove130 v13367/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove161;v09826/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove73 v13067/EN.Certificate.ReplayGluingRows.Block071.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove102 v12613/EN.Certificate.ReplayGluingRows.Block071.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove130 v13373/EN.Certificate.ReplayGluingRows.Bl\
    ock071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove161;v09819/EN.Certificate.ReplayGluin\
    gRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove73 v13074/EN.Certificate.Repl\
    ayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove102 v12606/EN.Certific\
    ate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove130 v13335/EN.\
    Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove161;v0\
    9854/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve73 v13088/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove102 v12645/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove130 v13354/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove161;v09840/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove73 v13104/EN.Certificate.ReplayGluingRows.Block071.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove102 v12627/EN.Certificate.ReplayGluingRows.Block071.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove130 v13380/EN.Certificate.ReplayGluingRows.Blo\
    ck071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove161;v02724/EN.Certificate.ReplayGluing\
    Rows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove23 v03059/EN.Certificate.Repla\
    yGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove44;v06364/EN.Certificat\
    e.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove76 v08903/EN.Cer\
    tificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove107 v0973\
    3/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove1\
    34 v10205/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove165;v02758/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove23 v03079/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove44"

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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
    ";;;;;;;;;;;v17706 v17832 v19162 v19681 v19162 v19681 v21142 v21265 v32549 v32584 v32771 v3284\
    9 v32771 v32849 v33972 v34023;v08356 v08927 v10451 v10771;v17700 v17825 v19154 v19672 v19145 v\
    19662 v21133 v21260 v32531 v32566 v32751 v32829 v32717 v32795 v33942 v33993;v17707 v17833 v191\
    63 v19682 v19164 v19683 v21143 v21266 v32547 v32582 v32766 v32844 v32769 v32847 v33970 v34021;\
    v08417 v09001 v10556 v10849;v17709 v17836 v19169 v19689 v19166 v19686 v21145 v21268 v32543 v32\
    578 v32762 v32840 v32744 v32822 v33966 v34017;v08410 v08994 v10507 v10816;v17708 v17835 v1916\
    8 v19688 v19165 v19685 v21144 v21267 v32538 v32573 v32757 v32835 v32736 v32814 v33960 v34011;v\
    05583 v06510 v09668 v10249;v18083 v22235 v21858 v24243 v27610 v28664 v32229 v32729 v25738 v283\
    61 v26428 v28427 v37043 v37310 v37085 v37388;v05548 v06468 v09626 v10228;v18085 v22236 v21860 \
    v24244 v27613 v28665 v32221 v32720 v25741 v28349 v26431 v28415 v37047 v37292 v37075 v37370;v05\
    611 v06545 v09680 v10261;v18090 v22239 v21866 v24251 v27615 v28671 v32236 v32737 v25742 v2835\
    8 v26433 v28424 v37048 v37303 v37081 v37381;v18088 v22242 v21863 v24250 v27616 v28668 v32231 v\
    32732 v25740 v28362 v26430 v28428 v37044 v37312 v37086 v37390;v18298 v22404 v22271 v24381 v276\
    54 v28730 v32295 v32807 v27565 v31680 v28378 v31720 v38826 v39026 v38869 v39117;v18301 v22405 \
    v22274 v24382 v27637 v28711 v32268 v32777 v27567 v31681 v28380 v31721 v38824 v39019 v38867 v39\
    110;v18300 v22406 v22273 v24374 v27655 v28731 v32287 v32798 v27556 v31654 v28368 v31703 v3880\
    3 v39001 v38846 v39092;v18306 v22409 v22280 v24388 v27660 v28737 v32302 v32815 v27569 v31662 v\
    28383 v31711 v38819 v39014 v38862 v39105;v18304 v22412 v22277 v24389 v27657 v28734 v32297 v328\
    10 v27572 v31686 v28386 v31726 v38828 v39028 v38871 v39119;v08231 v08714 v10375 v10706;v18452 \
    v22531 v25747 v26552 v26085 v28175 v32621 v32753 v28457 v38266 v37037 v38807 v33329 v39188 v41\
    141 v41184;v08271 v08756 v10328 v10608"

/-- Consecutive entries of Row011From000Witnesses, part 0. -/
noncomputable def Row011From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;v17706/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMove\
    s.Pa\
    rt0001.maskMove193 v17832/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0001.maskMove211 v19162/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0001.maskMove234 v19681/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0001.maskMove247 v19162/EN.Certificate.ReplayGluingRows.Block071.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v19681/EN.Certificate.ReplayGluingRows.Bloc\
    k071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v21142/EN.Certificate.ReplayGluingR\
    ows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove287 v21265/EN.Certificate.Repla\
    yGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove307 v32549/EN.Certifica\
    te.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove322 v32584/EN.C\
    ertificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove339 v32\
    771/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMov\
    e366 v32849/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002\
    .maskMove381 v32771/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0003.maskMove397 v32849/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0003.maskMove412 v33972/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0003.maskMove425 v34023/EN.Certificate.ReplayGluingRows.Block071.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0003.maskMove442;v08356/EN.Certificate.ReplayGluingRows.Block071.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove80 v08927/EN.Certificate.ReplayGluingRows.Blo\
    ck071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove137 v10451/EN.Certificate.ReplayGluing\
    Rows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove172 v10771/EN.Certificate.Repl\
    ayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove186;v17700/EN.Certific\
    ate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove195 v17825/EN.\
    Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove213 v1\
    9154/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve234 v19672/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove247 v19145/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove262 v19662/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove274 v21133/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove287 v21260/EN.Certificate.ReplayGluingRows.Block071.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove307 v32531/EN.Certificate.ReplayGluingRows.Block071.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove324 v32566/EN.Certificate.ReplayGluingRows.B\
    lock071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove341 v32751/EN.Certificate.ReplayGlui\
    ngRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove366 v32829/EN.Certificate.Re\
    playGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove381 v32717/EN.Certif\
    icate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove397 v32795/E\
    N.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove412 \
    v33942/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move425 v33993/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove442;v17707/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove194 v17833/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove212 v19163/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove234 v19682/EN.Certificate.ReplayGluingRows.Block071.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove247 v19164/EN.Certificate.ReplayGluingRows.Block07\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v19683/EN.Certificate.ReplayGluingRows\
    .Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v21143/EN.Certificate.ReplayGl\
    uingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove287 v21266/EN.Certificate.\
    ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove307 v32547/EN.Cert\
    ificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove323 v32582\
    /EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove34\
    0 v32766/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove366 v32844/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove381 v32769/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove397 v32847/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove412 v33970/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove425 v34021/EN.Certificate.ReplayGluingRows.Block071.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove442;v08417/EN.Certificate.ReplayGluingRows.Block\
    071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove80 v09001/EN.Certificate.ReplayGluingRow\
    s.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove137 v10556/EN.Certificate.ReplayG\
    luingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove172 v10849/EN.Certificate\
    .ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove186;v17709/EN.Cer\
    tificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove195 v1783\
    6/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove2\
    13 v19169/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove234 v19689/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0001.maskMove247 v19166/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0002.maskMove262 v19686/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0002.maskMove274 v21145/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0002.maskMove287 v21268/EN.Certificate.ReplayGluingRows.Block071.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0002.maskMove307 v32543/EN.Certificate.ReplayGluingRows.Bloc\
    k071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove324 v32578/EN.Certificate.ReplayGluingR\
    ows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove341 v32762/EN.Certificate.Repla\
    yGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove366 v32840/EN.Certifica\
    te.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove381 v32744/EN.C\
    ertificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove397 v32\
    822/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMov\
    e412 v33966/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003\
    .maskMove425 v34017/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0003.maskMove442;v08410/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove80 v08994/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove137 v10507/EN.Certificate.ReplayGluingRows.Block071.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove172 v10816/EN.Certificate.ReplayGluingRows.Block071.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove186;v17708/EN.Certificate.ReplayGluingRows.Blo\
    ck071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove195 v17835/EN.Certificate.ReplayGluing\
    Rows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove213 v19168/EN.Certificate.Repl\
    ayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v19688/EN.Certific\
    ate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove247 v19165/EN.\
    Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v1\
    9685/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve274 v21144/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove287 v21267/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove308 v32538/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove324 v32573/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove341 v32757/EN.Certificate.ReplayGluingRows.Block071.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove366 v32835/EN.Certificate.ReplayGluingRows.Block071.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove381 v32736/EN.Certificate.ReplayGluingRows.B\
    lock071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove397 v32814/EN.Certificate.ReplayGlui\
    ngRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove412 v33960/EN.Certificate.Re\
    playGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove425 v34011/EN.Certif\
    icate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove442;v05583/E\
    N.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove51 v\
    06510/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove108 v09668/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove166 v10249/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0001.maskMove179;v18083/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0001.maskMove196 v22235/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove214 v21858/EN.Certificate.ReplayGluingRows.Block071.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v24243/EN.Certificate.ReplayGluingRows.Block071\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v27610/EN.Certificate.ReplayGluingRows.\
    Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove263 v28664/EN.Certificate.ReplayGlu\
    ingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v32229/EN.Certificate.R\
    eplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove288 v32729/EN.Certi\
    ficate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove310 v25738/\
    EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove32\
    5 v28361/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove342 v26428/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove367 v28427/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove382 v37043/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove398 v37310/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove413 v37085/EN.Certificate.ReplayGluingRows.Block071.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove426 v37388/EN.Certificate.ReplayGluingRows.Block\
    071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove443;v05548/EN.Certificate.ReplayGluingRo\
    ws.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove51 v06468/EN.Certificate.ReplayG\
    luingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove108 v09626/EN.Certificate\
    .ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove166 v10228/EN.Cer\
    tificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove179;v1808\
    5/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove1\
    96 v22236/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove214 v21860/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0001.maskMove235 v24244/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0001.maskMove248 v27613/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0002.maskMove263 v28665/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0002.maskMove275 v32221/EN.Certificate.ReplayGluingRows.Block071.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0002.maskMove288 v32720/EN.Certificate.ReplayGluingRows.Bloc\
    k071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove310 v25741/EN.Certificate.ReplayGluingR\
    ows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v28349/EN.Certificate.Repla\
    yGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove342 v26431/EN.Certifica\
    te.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove367 v28415/EN.C\
    ertificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v37\
    047/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMov\
    e398 v37292/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003\
    .maskMove413 v37075/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0003.maskMove426 v37370/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0003.maskMove443;v05611/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove51 v06545/EN.Certificate.ReplayGluingRows.Block071.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove108 v09680/EN.Certificate.ReplayGluingRows.Block071.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove166 v10261/EN.Certificate.ReplayGluingRows.Blo\
    ck071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove179;v18090/EN.Certificate.ReplayGluing\
    Rows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove196 v22239/EN.Certificate.Repl\
    ayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove214 v21866/EN.Certific\
    ate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v24251/EN.\
    Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v2\
    7615/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve263 v28671/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove275 v32236/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove288 v32737/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove310 v25742/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove325 v28358/EN.Certificate.ReplayGluingRows.Block071.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove342 v26433/EN.Certificate.ReplayGluingRows.Block071.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove367 v28424/EN.Certificate.ReplayGluingRows.B\
    lock071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v37048/EN.Certificate.ReplayGlui\
    ngRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove398 v37303/EN.Certificate.Re\
    playGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove413 v37081/EN.Certif\
    icate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove426 v37381/E\
    N.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove443;\
    v18088/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move196 v22242/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove214 v21863/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove235 v24250/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove248 v27616/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove263 v28668/EN.Certificate.ReplayGluingRows.Block071.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v32231/EN.Certificate.ReplayGluingRows.Block07\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove288 v32732/EN.Certificate.ReplayGluingRows\
    .Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove310 v25740/EN.Certificate.ReplayGl\
    uingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v28362/EN.Certificate.\
    ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove342 v26430/EN.Cert\
    ificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove367 v28428\
    /EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove38\
    2 v37044/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove398 v37312/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove413 v37086/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove426 v37390/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove443"

/-- Consecutive entries of Row011From000Witnesses, part 1. -/
noncomputable def Row011From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v18298/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove197 v22404/EN.Certificate.ReplayGluingRows.Block071.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove215 v22271/EN.Certificate.ReplayGluingRows.Block\
    071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v24381/EN.Certificate.ReplayGluingRo\
    ws.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove250 v27654/EN.Certificate.Replay\
    GluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove265 v28730/EN.Certificat\
    e.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove276 v32295/EN.Ce\
    rtificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove289 v328\
    07/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    311 v27565/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove326 v31680/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove343 v28378/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove369 v31720/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove383 v38826/EN.Certificate.ReplayGluingRows.Block071.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove402 v39026/EN.Certificate.ReplayGluingRows.Block071.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove414 v38869/EN.Certificate.ReplayGluingRows.Blo\
    ck071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove428 v39117/EN.Certificate.ReplayGluing\
    Rows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove444;v18301/EN.Certificate.Repl\
    ayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove197 v22405/EN.Certific\
    ate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove215 v22274/EN.\
    Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v2\
    4382/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve250 v27637/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove265 v28711/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove276 v32268/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove289 v32777/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove311 v27567/EN.Certificate.ReplayGluingRows.Block071.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v31681/EN.Certificate.ReplayGluingRows.Block071.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove343 v28380/EN.Certificate.ReplayGluingRows.B\
    lock071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove369 v31721/EN.Certificate.ReplayGlui\
    ngRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v38824/EN.Certificate.Re\
    playGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove402 v39019/EN.Certif\
    icate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove414 v38867/E\
    N.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove428 \
    v39110/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move444;v18300/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove197 v22406/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove215 v22273/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove236 v24374/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove250 v27655/EN.Certificate.ReplayGluingRows.Block071.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove265 v28731/EN.Certificate.ReplayGluingRows.Block07\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove276 v32287/EN.Certificate.ReplayGluingRows\
    .Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove289 v32798/EN.Certificate.ReplayGl\
    uingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove311 v27556/EN.Certificate.\
    ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v31654/EN.Cert\
    ificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove343 v28368\
    /EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove36\
    9 v31703/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove383 v38803/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove402 v39001/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove414 v38846/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove428 v39092/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove444;v18306/EN.Certificate.ReplayGluingRows.Block071.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove197 v22409/EN.Certificate.ReplayGluingRows.Block\
    071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove215 v22280/EN.Certificate.ReplayGluingRo\
    ws.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v24388/EN.Certificate.Replay\
    GluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove250 v27660/EN.Certificat\
    e.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove265 v28737/EN.Ce\
    rtificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove276 v323\
    02/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    289 v32815/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove311 v27569/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove326 v31662/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove343 v28383/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove369 v31711/EN.Certificate.ReplayGluingRows.Block071.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove383 v38819/EN.Certificate.ReplayGluingRows.Block071.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove402 v39014/EN.Certificate.ReplayGluingRows.Blo\
    ck071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove414 v38862/EN.Certificate.ReplayGluing\
    Rows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove428 v39105/EN.Certificate.Repl\
    ayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove444;v18304/EN.Certific\
    ate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove197 v22412/EN.\
    Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove215 v2\
    2277/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve236 v24389/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove250 v27657/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove265 v28734/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove276 v32297/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove289 v32810/EN.Certificate.ReplayGluingRows.Block071.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove311 v27572/EN.Certificate.ReplayGluingRows.Block071.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v31686/EN.Certificate.ReplayGluingRows.B\
    lock071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove343 v28386/EN.Certificate.ReplayGlui\
    ngRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove369 v31726/EN.Certificate.Re\
    playGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v38828/EN.Certif\
    icate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove402 v39028/E\
    N.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove414 \
    v38871/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move428 v39119/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove444;v08231/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove77 v08714/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0001.maskMove135 v10375/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove170 v10706/EN.Certificate.ReplayGluingRows.Block071.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove185;v18452/EN.Certificate.ReplayGluingRows.Block071\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove206 v22531/EN.Certificate.ReplayGluingRows.\
    Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v25747/EN.Certificate.ReplayGlu\
    ingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove240 v26552/EN.Certificate.R\
    eplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove258 v26085/EN.Certi\
    ficate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v28175/\
    EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove28\
    2 v32621/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove299 v32753/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove317 v28457/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove335 v38266/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove359 v37037/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove374 v38807/EN.Certificate.ReplayGluingRows.Block071.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove391 v33329/EN.Certificate.ReplayGluingRows.Block\
    071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove407 v39188/EN.Certificate.ReplayGluingRo\
    ws.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove420 v41141/EN.Certificate.Replay\
    GluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove437 v41184/EN.Certificat\
    e.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove450;v08271/EN.Ce\
    rtificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove77 v0875\
    6/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove1\
    35 v10328/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove170 v10608/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0001.maskMove185"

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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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

end EN.Certificate.ReplayGluingRows.Block071.Rows008From000
end
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block071 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block071



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block071.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block071.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The serialized patterns and relabeling witnesses for the flag-pair cells. -/
def gluingRows : Array (Array (List PatternKey × List (ℕ × ReplayPermutation))) := #[
  EN.Certificate.ReplayGluingRows.Block071.Rows000From000.Row000From000,
  EN.Certificate.ReplayGluingRows.Block071.Rows000From000.Row001From000,
  EN.Certificate.ReplayGluingRows.Block071.Rows000From000.Row002From000,
  EN.Certificate.ReplayGluingRows.Block071.Rows000From000.Row003From000,
  EN.Certificate.ReplayGluingRows.Block071.Rows000From000.Row004From000,
  EN.Certificate.ReplayGluingRows.Block071.Rows000From000.Row005From000,
  EN.Certificate.ReplayGluingRows.Block071.Rows000From000.Row006From000,
  EN.Certificate.ReplayGluingRows.Block071.Rows000From000.Row007From000,
  EN.Certificate.ReplayGluingRows.Block071.Rows008From000.Row008From000,
  EN.Certificate.ReplayGluingRows.Block071.Rows008From000.Row009From000,
  EN.Certificate.ReplayGluingRows.Block071.Rows008From000.Row010From000,
  EN.Certificate.ReplayGluingRows.Block071.Rows008From000.Row011From000,
  EN.Certificate.ReplayGluingRows.Block071.Rows008From000.Row012From000,
  EN.Certificate.ReplayGluingRows.Block071.Rows008From000.Row013From000,
  EN.Certificate.ReplayGluingRows.Block071.Rows008From000.Row014From000,
  EN.Certificate.ReplayGluingRows.Block071.Rows008From000.Row015From000,
  EN.Certificate.ReplayGluingRows.Block071.Rows016From000.Row016From000,
  EN.Certificate.ReplayGluingRows.Block071.Rows016From000.Row017From000,
  EN.Certificate.ReplayGluingRows.Block071.Rows016From000.Row018From000,
  EN.Certificate.ReplayGluingRows.Block071.Rows016From000.Row019From000,
  EN.Certificate.ReplayGluingRows.Block071.Rows016From000.Row020From000,
  EN.Certificate.ReplayGluingRows.Block071.Rows016From000.Row021From000,
  EN.Certificate.ReplayGluingRows.Block071.Rows016From000.Row022From000,
  EN.Certificate.ReplayGluingRows.Block071.Rows016From000.Row023From000,
  EN.Certificate.ReplayGluingRows.Block071.Rows024From000.Row024From000,
  EN.Certificate.ReplayGluingRows.Block071.Rows024From000.Row025From000,
  EN.Certificate.ReplayGluingRows.Block071.Rows024From000.Row026From000,
  EN.Certificate.ReplayGluingRows.Block071.Rows024From000.Row027From000,
  EN.Certificate.ReplayGluingRows.Block071.Rows024From000.Row028From000,
  EN.Certificate.ReplayGluingRows.Block071.Rows024From000.Row029From000,
  EN.Certificate.ReplayGluingRows.Block071.Rows024From000.Row030From000,
  EN.Certificate.ReplayGluingRows.Block071.Rows024From000.Row031From000,
  EN.Certificate.ReplayGluingRows.Block071.Rows032From000.Row032From000,
  EN.Certificate.ReplayGluingRows.Block071.Rows032From000.Row033From000
]

/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
  (((gluingRows[i.val]?.getD #[])[j.val]?.getD ([], [])).1)

theorem cellsOK (i j : Fin block.flags.size) (hupper : i ≤ j) :
    ∃ F G, decodeFlag root block.flags[i.val] = some F ∧
      decodeFlag root block.flags[j.val] = some G ∧
      RootedFlag.replayGluing F G = some (keys i j) := by
  fin_cases i
  · exact EN.Certificate.ReplayGluingRows.Block071.Rows000From000.Row000From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block071.Rows000From000.Row001From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block071.Rows000From000.Row002From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block071.Rows000From000.Row003From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block071.Rows000From000.Row004From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block071.Rows000From000.Row005From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block071.Rows000From000.Row006From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block071.Rows000From000.Row007From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block071.Rows008From000.Row008From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block071.Rows008From000.Row009From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block071.Rows008From000.Row010From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block071.Rows008From000.Row011From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block071.Rows008From000.Row012From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block071.Rows008From000.Row013From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block071.Rows008From000.Row014From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block071.Rows008From000.Row015From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block071.Rows016From000.Row016From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block071.Rows016From000.Row017From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block071.Rows016From000.Row018From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block071.Rows016From000.Row019From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block071.Rows016From000.Row020From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block071.Rows016From000.Row021From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block071.Rows016From000.Row022From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block071.Rows016From000.Row023From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block071.Rows024From000.Row024From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block071.Rows024From000.Row025From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block071.Rows024From000.Row026From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block071.Rows024From000.Row027From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block071.Rows024From000.Row028From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block071.Rows024From000.Row029From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block071.Rows024From000.Row030From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block071.Rows024From000.Row031From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block071.Rows032From000.Row032From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block071.Rows032From000.Row033From000OK j hupper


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
    EN.Certificate.ReplaySquareRows.Block071.matrixQ (reflectUpperKeys keys)

theorem table_nonneg {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate table (fun K => tK K H w D) :=
  replayBlock_nonneg_upper H w D block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block071.matrixQ_eq
    (fun i j hij _ => keys_eq i j hij) weightsOK hD hmax hw

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := replayBlockTerms EN.Certificate.ReplaySquareRows.Block071.matrixQ
    (reflectUpperKeys keys)

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ block.flags.size) : ReplayTerms :=
  replayBlockTermsSlice EN.Certificate.ReplaySquareRows.Block071.matrixQ (reflectUpperKeys keys)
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


end EN.Certificate.ReplayVerifiedBlock.Block071
end
end
