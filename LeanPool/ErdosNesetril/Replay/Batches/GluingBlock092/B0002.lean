/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.RowLiteral
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block089.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Targets
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000



public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingTemplateBridge
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P071

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block092.Rows024From000

open EN.Certificate.ReplayGluingRows.Block092
    EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 024 starting at column 000. -/
noncomputable def Row024From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;v18207 v25628 v19032 v25999 v19032 v25999 v20812 v30309 v18620 v25847 \
    v19522 v26737 v19522 v26737 v20938 v30756;v18202 v25622 v19026 v25992 v19019 v25984 v20808 v30\
    304 v18614 v25840 v19515 v26729 v19507 v26720 v20933 v30750;v18209 v25631 v19035 v26004 v1903\
    6 v26001 v20813 v30310 v18623 v25849 v19526 v26740 v19527 v26742 v20940 v30758;v22163 v25756 v\
    26081 v28173 v22730 v26562 v30502 v34877 v22902 v30433 v26997 v36794 v23260 v30910 v30995 v378\
    93;v22164 v25758 v26079 v28178 v22732 v26567 v30500 v34903 v22901 v30437 v26994 v36792 v23261 \
    v30914 v30993 v37896;v22160 v25755 v26078 v28187 v22726 v26561 v30498 v34904 v22898 v30432 v26\
    993 v36790 v23256 v30908 v30990 v37890;v22147 v25740 v26071 v28185 v22711 v26544 v30487 v3488\
    3 v22887 v30419 v26985 v36781 v23243 v30893 v30977 v37875;v22165 v25760 v26083 v28188 v22731 v\
    26565 v30499 v34891 v22902 v30433 v26995 v36791 v23260 v30910 v30992 v37891;v18238 v19079 v256\
    84 v26045 v18659 v19580 v25895 v26807 v19127 v20841 v26194 v30344 v19638 v20974 v26875 v30799;\
    v18237 v19077 v25682 v26043 v18657 v19577 v25892 v26803 v19122 v20839 v26188 v30342 v19632 v20\
    971 v26869 v30796"

/-- The serialization and relabeling witnesses for row 024 from column 000. -/
noncomputable def Row024From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;v18207/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove241 v25628/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove260 v19032/EN.Certificate.ReplayGluingRows.Block092.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v25999/EN.Certificate.ReplayGluingRows.Block09\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove300 v19032/EN.Certificate.ReplayGluingRows\
    .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove323 v25999/EN.Certificate.ReplayGl\
    uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove341 v20812/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove366 v30309/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove401 v18620\
    /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove44\
    0 v25847/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove467 v19522/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove490 v26737/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove510 v19522/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove535 v26737/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove554 v20938/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove580 v30756/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove613;v18202/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v25622/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove261 v19026/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v25992/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove300 v190\
    19/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    323 v25984/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove341 v20808/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove368 v30304/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove403 v18614/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove440 v25840/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove467 v19515/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove490 v26729/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove510 v19507/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove535 v26720/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove554 v20933/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove582 v30750/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove615;v1\
    8209/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve240 v25631/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove261 v19035/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove281 v26004/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove300 v19036/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove323 v26001/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove341 v20813/EN.Certificate.ReplayGluingRows.Block092.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove369 v30310/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove404 v18623/EN.Certificate.ReplayGlui\
    ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove439 v25849/EN.Certificate.Re\
    playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove466 v19526/EN.Certif\
    icate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove490 v26740/E\
    N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove510 \
    v19527/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move535 v26742/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove554 v20940/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove583 v30758/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove616;v22163/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove244 v25756/EN.Certificate.ReplayGluingRows.Block092.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove263 v26081/EN.Certificate.ReplayGluingRows.Block09\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove284 v28173/EN.Certificate.ReplayGluingRows\
    .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove303 v22730/EN.Certificate.ReplayGl\
    uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v26562/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove343 v30502/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove374 v34877\
    /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove40\
    9 v22902/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove442 v30433/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove469 v26997/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove492 v36794/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove513 v23260/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove538 v30910/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove557 v30995/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove588 v37893/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove621;v22164/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove244 v25758/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove263 v26079/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove284 v281\
    78/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    303 v22732/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove325 v26567/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove343 v30500/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove375 v34903/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove410 v22901/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove442 v30437/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove469 v26994/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove492 v36792/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove512 v23261/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove538 v30914/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove557 v30993/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove589 v3\
    7896/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve622;v22160/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove244 v25755/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove263 v26078/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove284 v28187/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove303 v22726/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v26561/EN.Certificate.ReplayGluingRows.Block092.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove343 v30498/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove374 v34904/EN.Certificate.ReplayGlui\
    ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove409 v22898/EN.Certificate.Re\
    playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove442 v30432/EN.Certif\
    icate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove469 v26993/E\
    N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove493 \
    v36790/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move512 v23256/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove538 v30908/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove557 v30990/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove588 v37890/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove621;v22147/EN.Certificate.ReplayGluingRows.Block092.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove244 v25740/EN.Certificate.ReplayGluingRows.Block09\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove263 v26071/EN.Certificate.ReplayGluingRows\
    .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove284 v28185/EN.Certificate.ReplayGl\
    uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove303 v22711/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v26544/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove343 v30487\
    /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove37\
    4 v34883/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove409 v22887/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove442 v30419/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove469 v26985/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove493 v36781/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove513 v23243/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove538 v30893/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove557 v30977/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove588 v37875/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove621;v22165/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove244 v25760/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove263 v260\
    83/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    284 v28188/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove303 v22731/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove325 v26565/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove343 v30499/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove375 v34891/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove410 v22902/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove443 v30433/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove470 v26995/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove493 v36791/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove513 v23260/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove539 v30910/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove558 v3\
    0992/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve589 v37891/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove622;v18238/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove248 v19079/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove268 v25684/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove288 v26045/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove307 v18659/EN.Certificate.ReplayGluingRows.Block092.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove329 v19580/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove347 v25895/EN.Certificate.ReplayGlui\
    ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v26807/EN.Certificate.Re\
    playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove418 v19127/EN.Certif\
    icate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove448 v20841/E\
    N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove474 \
    v26194/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move497 v30344/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove518 v19638/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove543 v20974/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove562 v26875/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove598 v30799/EN.Certificate.ReplayGluingRows.Block092.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove631;v18237/EN.Certificate.ReplayGluingRows.Block09\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v19077/EN.Certificate.ReplayGluingRows\
    .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v25682/EN.Certificate.ReplayGl\
    uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove288 v26043/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove306 v18657/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove329 v19577\
    /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove34\
    7 v25892/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove383 v26803/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove418 v19122/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove448 v20839/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove474 v26188/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove497 v30342/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove518 v19632/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove543 v20971/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove562 v26869/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove598 v30796/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove631"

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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
    ";;;;;;;;;;;;;;;;;;;;;;;;;v18201 v25621 v19018 v25983 v19018 v25983 v20807 v30303 v18613 v2583\
    9 v19506 v26719 v19506 v26719 v20932 v30749;v18204 v25627 v19022 v25989 v19030 v25994 v20810 v\
    30306 v18617 v25842 v19511 v26723 v19520 v26734 v20936 v30753;v22157 v25749 v26066 v28139 v227\
    23 v26554 v30497 v34874 v22897 v30427 v26991 v36788 v23254 v30903 v30989 v37886;v22158 v25751 \
    v26064 v28140 v22725 v26559 v30495 v34894 v22896 v30431 v26986 v36783 v23255 v30907 v30987 v37\
    889;v22154 v25748 v26063 v28143 v22719 v26553 v30493 v34895 v22893 v30426 v26985 v36781 v2325\
    0 v30901 v30984 v37883;v22146 v25739 v26062 v28142 v22710 v26543 v30486 v34880 v22886 v30418 v\
    26984 v36780 v23242 v30892 v30976 v37874;v22159 v25753 v26068 v28144 v22724 v26557 v30494 v348\
    86 v22897 v30427 v26989 v36784 v23254 v30903 v30986 v37884;v18227 v19066 v25674 v26034 v18646 \
    v19565 v25880 v26790 v19121 v20835 v26187 v30337 v19631 v20967 v26867 v30791;v18226 v19064 v25\
    671 v26030 v18644 v19562 v25877 v26786 v19116 v20832 v26181 v30334 v19625 v20963 v26861 v30787"

/-- The serialization and relabeling witnesses for row 025 from column 000. -/
noncomputable def Row025From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;v18201/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove241 v25621/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0002.maskMove260 v19018/EN.Certificate.ReplayGluingRows.Block092.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v25983/EN.Certificate.ReplayGluingRows.Block0\
    92.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove300 v19018/EN.Certificate.ReplayGluingRow\
    s.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove323 v25983/EN.Certificate.ReplayG\
    luingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove341 v20807/EN.Certificate\
    .ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove366 v30303/EN.Cer\
    tificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove401 v1861\
    3/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove4\
    40 v25839/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.m\
    askMove467 v19506/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0003.maskMove490 v26719/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0003.maskMove510 v19506/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0004.maskMove535 v26719/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0004.maskMove554 v20932/EN.Certificate.ReplayGluingRows.Block092.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0004.maskMove580 v30749/EN.Certificate.ReplayGluingRows.Bloc\
    k092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove613;v18204/EN.Certificate.ReplayGluingR\
    ows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove240 v25627/EN.Certificate.Repla\
    yGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove260 v19022/EN.Certifica\
    te.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v25989/EN.C\
    ertificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove300 v19\
    030/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMov\
    e323 v25994/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002\
    .maskMove341 v20810/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0002.maskMove367 v30306/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0003.maskMove402 v18617/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0003.maskMove439 v25842/EN.Certificate.ReplayGluingRows.Block092.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0003.maskMove466 v19511/EN.Certificate.ReplayGluingRows.Block092.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove490 v26723/EN.Certificate.ReplayGluingRows.Bl\
    ock092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove510 v19520/EN.Certificate.ReplayGluin\
    gRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove535 v26734/EN.Certificate.Rep\
    layGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove554 v20936/EN.Certifi\
    cate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove581 v30753/EN\
    .Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove614;v\
    22157/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
    ove244 v25749/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    02.maskMove263 v26066/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0002.maskMove284 v28139/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0002.maskMove303 v22723/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0002.maskMove325 v26554/EN.Certificate.ReplayGluingRows.Block092.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0002.maskMove343 v30497/EN.Certificate.ReplayGluingRows.Block092\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove374 v34874/EN.Certificate.ReplayGluingRows.\
    Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove409 v22897/EN.Certificate.ReplayGlu\
    ingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove442 v30427/EN.Certificate.R\
    eplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove469 v26991/EN.Certi\
    ficate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove492 v36788/\
    EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove51\
    2 v23254/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove538 v30903/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove557 v30989/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove588 v37886/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove621;v22158/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove244 v25751/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove263 v26064/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove284 v28140/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove303 v22725/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v26559/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove343 v30495/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove375 v348\
    94/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    410 v22896/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove442 v30431/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove469 v26986/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove492 v36783/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove512 v23255/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove538 v30907/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove557 v30987/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove589 v37889/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove622;v22154/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove244 v25748/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove263 v26063/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove284 v2\
    8143/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve303 v22719/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove325 v26553/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove343 v30493/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove374 v34895/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove409 v22893/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove442 v30426/EN.Certificate.ReplayGluingRows.Block092.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove469 v26985/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove492 v36781/EN.Certificate.ReplayGlui\
    ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove512 v23250/EN.Certificate.Re\
    playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove538 v30901/EN.Certif\
    icate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove557 v30984/E\
    N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove588 \
    v37883/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move621;v22146/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove244 v25739/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove263 v26062/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove284 v28142/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove303 v22710/EN.Certificate.ReplayGluingRows.Block092.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v26543/EN.Certificate.ReplayGluingRows.Block09\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove343 v30486/EN.Certificate.ReplayGluingRows\
    .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove374 v34880/EN.Certificate.ReplayGl\
    uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove409 v22886/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove442 v30418/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove469 v26984\
    /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove49\
    3 v36780/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove512 v23242/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove538 v30892/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove557 v30976/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove588 v37874/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove621;v22159/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove244 v25753/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove263 v26068/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove284 v28144/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove303 v22724/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v26557/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove343 v304\
    94/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    375 v34886/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove410 v22897/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove443 v30427/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove470 v26989/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove492 v36784/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove512 v23254/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove539 v30903/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove558 v30986/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove589 v37884/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove622;v18227/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v19066/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v2\
    5674/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve287 v26034/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove306 v18646/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove329 v19565/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove347 v25880/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove383 v26790/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove418 v19121/EN.Certificate.ReplayGluingRows.Block092.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove448 v20835/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove474 v26187/EN.Certificate.ReplayGlui\
    ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove497 v30337/EN.Certificate.Re\
    playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove518 v19631/EN.Certif\
    icate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove543 v20967/E\
    N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove562 \
    v26867/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move598 v30791/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove631;v18226/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove248 v19064/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove268 v25671/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove287 v26030/EN.Certificate.ReplayGluingRows.Block092.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove306 v18644/EN.Certificate.ReplayGluingRows.Block09\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove329 v19562/EN.Certificate.ReplayGluingRows\
    .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove347 v25877/EN.Certificate.ReplayGl\
    uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v26786/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove418 v19116/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove448 v20832\
    /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove47\
    4 v26181/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove497 v30334/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove518 v19625/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove543 v20963/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove562 v26861/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove598 v30787/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove631"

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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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

end EN.Certificate.ReplayGluingRows.Block092.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block092.Rows024From000

open EN.Certificate.ReplayGluingRows.Block092
    EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 026 starting at column 000. -/
noncomputable def Row026From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v18215 v25640 v19048 v26015 v19048 v26015 v20819 v30317 v18632 v2585\
    8 v19545 v26760 v19545 v26760 v20949 v30769;v22172 v25767 v26099 v28163 v22745 v26575 v30517 v\
    34875 v22911 v30443 v27013 v36814 v23274 v30926 v31015 v37913;v22173 v25776 v26090 v28164 v227\
    47 v26595 v30513 v34899 v22910 v30454 v27004 v36807 v23275 v30937 v31011 v37921;v22162 v25761 \
    v26084 v28167 v22729 v26568 v30501 v34900 v22900 v30436 v26997 v36794 v23259 v30913 v30994 v37\
    895;v22149 v25746 v26077 v28166 v22714 v26551 v30490 v34881 v22889 v30423 v26991 v36788 v2324\
    6 v30898 v30981 v37880;v22174 v25781 v26104 v28168 v22746 v26590 v30508 v34888 v22911 v30443 v\
    27008 v36802 v23274 v30926 v31006 v37904;v18245 v19090 v25692 v26054 v18671 v19597 v25911 v268\
    30 v19139 v20851 v26209 v30356 v19656 v20989 v26893 v30817;v18241 v19081 v25684 v26045 v18662 \
    v19582 v25896 v26808 v19125 v20842 v26191 v30345 v19636 v20975 v26872 v30800"

/-- The serialization and relabeling witnesses for row 026 from column 000. -/
noncomputable def Row026From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v18215/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove241 v25640/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove260 v19048/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v26015/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove300 v19048/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove323 v26015/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove341 v20819/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove366 v30317/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove401 v186\
    32/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    440 v25858/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove467 v19545/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove490 v26760/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove510 v19545/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove535 v26760/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove554 v20949/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove580 v30769/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove613;v22172/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove244 v25767/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove263 v26099/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove284 v28163/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove303 v2\
    2745/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve325 v26575/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove343 v30517/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove374 v34875/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove409 v22911/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove442 v30443/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove469 v27013/EN.Certificate.ReplayGluingRows.Block092.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove493 v36814/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove512 v23274/EN.Certificate.ReplayGlui\
    ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove538 v30926/EN.Certificate.Re\
    playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove557 v31015/EN.Certif\
    icate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove588 v37913/E\
    N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove621;\
    v22173/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move244 v25776/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove263 v26090/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove284 v28164/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove303 v22747/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove325 v26595/EN.Certificate.ReplayGluingRows.Block092.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove343 v30513/EN.Certificate.ReplayGluingRows.Block09\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove375 v34899/EN.Certificate.ReplayGluingRows\
    .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove409 v22910/EN.Certificate.ReplayGl\
    uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove442 v30454/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove469 v27004/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove492 v36807\
    /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove51\
    2 v23275/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove538 v30937/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove557 v31011/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove589 v37921/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove621;v22162/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove244 v25761/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove263 v26084/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove284 v28167/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove303 v22729/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v26568/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove343 v30501/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove374 v349\
    00/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    409 v22900/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove442 v30436/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove469 v26997/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove493 v36794/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove512 v23259/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove538 v30913/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove557 v30994/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove588 v37895/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove621;v22149/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove244 v25746/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove263 v26077/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove284 v2\
    8166/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve303 v22714/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove325 v26551/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove343 v30490/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove374 v34881/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove409 v22889/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove442 v30423/EN.Certificate.ReplayGluingRows.Block092.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove469 v26991/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove493 v36788/EN.Certificate.ReplayGlui\
    ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove513 v23246/EN.Certificate.Re\
    playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove538 v30898/EN.Certif\
    icate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove557 v30981/E\
    N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove588 \
    v37880/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move621;v22174/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove244 v25781/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove263 v26104/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove284 v28168/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove303 v22746/EN.Certificate.ReplayGluingRows.Block092.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v26590/EN.Certificate.ReplayGluingRows.Block09\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove343 v30508/EN.Certificate.ReplayGluingRows\
    .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove375 v34888/EN.Certificate.ReplayGl\
    uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove410 v22911/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove443 v30443/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove470 v27008\
    /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove49\
    3 v36802/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove513 v23274/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove539 v30926/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove558 v31006/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove589 v37904/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove622;v18245/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v19090/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v25692/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove288 v26054/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove306 v18671/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove329 v19597/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove347 v259\
    11/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    383 v26830/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove418 v19139/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove448 v20851/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove474 v26209/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove497 v30356/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove518 v19656/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove543 v20989/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove562 v26893/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove598 v30817/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove631;v18241/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v19081/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v2\
    5684/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve287 v26045/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove306 v18662/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove329 v19582/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove347 v25896/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove383 v26808/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove418 v19125/EN.Certificate.ReplayGluingRows.Block092.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove448 v20842/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove474 v26191/EN.Certificate.ReplayGlui\
    ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove497 v30345/EN.Certificate.Re\
    playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove518 v19636/EN.Certif\
    icate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove543 v20975/E\
    N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove562 \
    v26872/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move598 v30800/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove631"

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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v24226 v26444 v26626 v28195 v26626 v28195 v35141 v35172 v27006 v367\
    98 v31003 v37902 v31003 v37902 v38024 v43674;v24227 v26445 v26625 v28196 v26638 v28237 v35144 \
    v35175 v27000 v36797 v30997 v37901 v31009 v37919 v38021 v43676;v24222 v26439 v26617 v28199 v26\
    619 v28239 v35145 v35176 v26995 v36791 v30992 v37891 v30994 v37895 v38018 v43667;v24216 v2643\
    2 v26609 v28198 v26602 v28205 v35142 v35173 v26989 v36784 v30986 v37884 v30981 v37880 v38015 v\
    43663;v24230 v26449 v26630 v28200 v26640 v28229 v35143 v35174 v27008 v36802 v31006 v37904 v310\
    15 v37913 v38026 v43675;v22213 v22796 v25902 v26815 v22946 v23318 v30477 v30967 v26308 v30569 \
    v30577 v36854 v27114 v31079 v36908 v37973;v22208 v22785 v25893 v26804 v22941 v23308 v30471 v30\
    957 v26301 v30556 v30553 v36838 v27089 v31058 v36887 v37949"

/-- The serialization and relabeling witnesses for row 027 from column 000. -/
noncomputable def Row027From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v24226/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0001.maskMove245 v26444/EN.Certificate.ReplayGluingRows.Block092.\
      SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove264 v26626/EN.Certificate.ReplayGluing\
      Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove285 v28195/EN.Certificat\
      e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove304 v26626\
      /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
      Move326 v28195/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0002.maskMove344 v35141/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0002.maskMove376 v35172/EN.Certificate.ReplayGluingRows.Block092.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove411 v27006/EN.Certificate.ReplayGluingRows\
      .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove445 v36798/EN.Certificate.Re\
      playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove471 v31003/EN.\
      Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
      494 v37902/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0004.maskMove514 v31003/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0004.maskMove540 v37902/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0004.maskMove559 v38024/EN.Certificate.ReplayGluingRows.Blo\
      ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove590 v43674/EN.Certificate.Replay\
      GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove623;v24227/EN.Cert\
      ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove245 \
      v26445/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      2.maskMove264 v26625/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
      kMoves.Part0002.maskMove285 v28196/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0002.maskMove304 v26638/EN.Certificate.ReplayGluingRows.Block09\
      2.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v28237/EN.Certificate.ReplayGlui\
      ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove344 v35144/EN.Certific\
      ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove377 v351\
      75/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
      skMove412 v27000/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
      es.Part0003.maskMove444 v36797/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0003.maskMove471 v30997/EN.Certificate.ReplayGluingRows.Block092.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove494 v37901/EN.Certificate.ReplayGluingRo\
      ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove514 v31009/EN.Certificate.\
      ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove540 v37919/E\
      N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
      ve559 v38021/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
      art0004.maskMove591 v43676/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
      b7.MaskMoves.Part0004.maskMove624;v24222/EN.Certificate.ReplayGluingRows.Block092.Shared\
      Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove245 v26439/EN.Certificate.ReplayGluingRows.B\
      lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove264 v26617/EN.Certificate.Repl\
      ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove285 v28199/EN.Ce\
      rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove30\
      4 v26619/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      002.maskMove326 v28239/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
      askMoves.Part0002.maskMove344 v35145/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
      b657caa4c1b7.MaskMoves.Part0002.maskMove376 v35176/EN.Certificate.ReplayGluingRows.Block\
      092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove411 v26995/EN.Certificate.ReplayGl\
      uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove444 v36791/EN.Certif\
      icate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove471 v3\
      0992/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
      maskMove494 v37891/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
      oves.Part0004.maskMove514 v30994/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0004.maskMove540 v37895/EN.Certificate.ReplayGluingRows.Block092.\
      SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove559 v38018/EN.Certificate.ReplayGluing\
      Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove590 v43667/EN.Certificat\
      e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove623;v24216\
      /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
      Move246 v26432/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0002.maskMove265 v26609/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0002.maskMove285 v28198/EN.Certificate.ReplayGluingRows.Block092.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove304 v26602/EN.Certificate.ReplayGluingRows\
      .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v28205/EN.Certificate.Re\
      playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove344 v35142/EN.\
      Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
      376 v35173/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0003.maskMove411 v26989/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0003.maskMove445 v36784/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0003.maskMove472 v30986/EN.Certificate.ReplayGluingRows.Blo\
      ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove494 v37884/EN.Certificate.Replay\
      GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove514 v30981/EN.Cert\
      ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove540 \
      v37880/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      4.maskMove559 v38015/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
      kMoves.Part0004.maskMove592 v43663/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0004.maskMove625;v24230/EN.Certificate.ReplayGluingRows.Block09\
      2.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove245 v26449/EN.Certificate.ReplayGlui\
      ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove264 v26630/EN.Certific\
      ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove285 v282\
      00/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
      skMove304 v26640/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
      es.Part0002.maskMove326 v28229/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0002.maskMove344 v35143/EN.Certificate.ReplayGluingRows.Block092.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove377 v35174/EN.Certificate.ReplayGluingRo\
      ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove412 v27008/EN.Certificate.\
      ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove444 v36802/E\
      N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
      ve471 v31006/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
      art0003.maskMove494 v37904/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
      b7.MaskMoves.Part0004.maskMove514 v31015/EN.Certificate.ReplayGluingRows.Block092.Shared\
      Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove540 v37913/EN.Certificate.ReplayGluingRows.B\
      lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove559 v38026/EN.Certificate.Repl\
      ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove591 v43675/EN.Ce\
      rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove62\
      4;v22213/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      001.maskMove249 v22796/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
      askMoves.Part0002.maskMove269 v25902/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
      b657caa4c1b7.MaskMoves.Part0002.maskMove289 v26815/EN.Certificate.ReplayGluingRows.Block\
      092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove308 v22946/EN.Certificate.ReplayGl\
      uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove330 v23318/EN.Certif\
      icate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove348 v3\
      0477/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
      maskMove384 v30967/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
      oves.Part0003.maskMove419 v26308/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0003.maskMove449 v30569/EN.Certificate.ReplayGluingRows.Block092.\
      SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove475 v30577/EN.Certificate.ReplayGluing\
      Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove498 v36854/EN.Certificat\
      e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove519 v27114\
      /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
      Move544 v31079/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0004.maskMove563 v36908/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0004.maskMove599 v37973/EN.Certificate.ReplayGluingRows.Block092.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove632;v22208/EN.Certificate.ReplayGluingRows\
      .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove249 v22785/EN.Certificate.Re\
      playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v25893/EN.\
      Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
      289 v26804/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0002.maskMove308 v22941/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0002.maskMove330 v23308/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0002.maskMove348 v30471/EN.Certificate.ReplayGluingRows.Blo\
      ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove384 v30957/EN.Certificate.Replay\
      GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove419 v26301/EN.Cert\
      ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove449 \
      v30556/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      3.maskMove475 v30553/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
      kMoves.Part0003.maskMove498 v36838/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0004.maskMove519 v27089/EN.Certificate.ReplayGluingRows.Block09\
      2.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove544 v31058/EN.Certificate.ReplayGlui\
      ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove563 v36887/EN.Certific\
      ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove599 v379\
      49/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
      skMove632"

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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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

end EN.Certificate.ReplayGluingRows.Block092.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block092.Rows024From000

open EN.Certificate.ReplayGluingRows.Block092
    EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 028 starting at column 000. -/
noncomputable def Row028From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v24232 v26451 v26633 v28242 v26633 v28242 v35160 v35191 v26999 v36\
    805 v30998 v37917 v30998 v37917 v38020 v43679;v24223 v26440 v26620 v28248 v26618 v28244 v3516\
    1 v35192 v26994 v36792 v30993 v37896 v30991 v37894 v38017 v43668;v24217 v26433 v26612 v28247 v\
    26601 v28206 v35150 v35181 v26986 v36783 v30987 v37889 v30978 v37879 v38013 v43664;v24233 v264\
    53 v26645 v28249 v26635 v28230 v35157 v35188 v27004 v36807 v31011 v37921 v31000 v37912 v38022 \
    v43677;v22214 v22798 v25915 v26834 v22945 v23320 v30480 v30970 v26304 v30567 v30580 v36861 v27\
    100 v31077 v36902 v37975;v22209 v22787 v25897 v26809 v22940 v23309 v30473 v30959 v26299 v3055\
    4 v30554 v36841 v27084 v31056 v36885 v37951"

/-- The serialization and relabeling witnesses for row 028 from column 000. -/
noncomputable def Row028From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v24232/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove245 v26451/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove264 v26633/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove285 v28242/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove304 v26633/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v28242/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove344 v35160/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove376 v35191/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove411 v2\
    6999/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve445 v36805/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove471 v30998/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove494 v37917/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove514 v30998/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove540 v37917/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove559 v38020/EN.Certificate.ReplayGluingRows.Block092.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove590 v43679/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove623;v24223/EN.Certificate.ReplayGlui\
    ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove246 v26440/EN.Certificate.Re\
    playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove265 v26620/EN.Certif\
    icate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove285 v28248/E\
    N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove304 \
    v26618/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move326 v28244/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove344 v35161/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove376 v35192/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove411 v26994/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove445 v36792/EN.Certificate.ReplayGluingRows.Block092.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove472 v30993/EN.Certificate.ReplayGluingRows.Block09\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove494 v37896/EN.Certificate.ReplayGluingRows\
    .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove514 v30991/EN.Certificate.ReplayGl\
    uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove540 v37894/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove559 v38017/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove590 v43668\
    /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove62\
    3;v24217/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove246 v26433/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove265 v26612/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove285 v28247/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove304 v26601/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove326 v28206/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove344 v35150/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove378 v35181/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove413 v26986/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove445 v36783/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove472 v30987/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove494 v378\
    89/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    514 v30978/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove540 v37879/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove559 v38013/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove592 v43664/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove625;v24233/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove246 v26453/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove265 v26645/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove285 v28249/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove304 v26635/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v28230/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove344 v35157/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove379 v3\
    5188/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve414 v27004/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove445 v36807/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove472 v31011/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove494 v37921/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove515 v31000/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove540 v37912/EN.Certificate.ReplayGluingRows.Block092.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove559 v38022/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove592 v43677/EN.Certificate.ReplayGlui\
    ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove627;v22214/EN.Certificate.Re\
    playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove249 v22798/EN.Certif\
    icate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v25915/E\
    N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove289 \
    v26834/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move308 v22945/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove330 v23320/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove348 v30480/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove385 v30970/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove420 v26304/EN.Certificate.ReplayGluingRows.Block092.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove449 v30567/EN.Certificate.ReplayGluingRows.Block09\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove475 v30580/EN.Certificate.ReplayGluingRows\
    .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove498 v36861/EN.Certificate.ReplayGl\
    uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove520 v27100/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove544 v31077/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove563 v36902\
    /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove60\
    0 v37975/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove633;v22209/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove249 v22787/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove269 v25897/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove289 v26809/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove308 v22940/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove330 v23309/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove348 v30473/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove384 v30959/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove419 v26299/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove449 v30554/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove475 v305\
    54/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    498 v36841/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove520 v27084/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove544 v31056/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove563 v36885/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove599 v37951/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove632"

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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v24221 v26438 v26616 v28253 v26616 v28253 v35162 v35193 v26993 v3\
    6790 v30990 v37890 v30990 v37890 v38016 v43665;v24214 v26430 v26608 v28251 v26599 v28209 v3515\
    1 v35182 v26985 v36781 v30984 v37883 v30977 v37875 v38012 v43660;v24224 v26442 v26623 v28254 v\
    26622 v28233 v35158 v35189 v26997 v36794 v30994 v37895 v30995 v37893 v38018 v43667;v22206 v227\
    83 v25896 v26808 v22938 v23306 v30471 v30957 v26300 v30551 v30555 v36840 v27087 v31053 v36887 \
    v37949;v22205 v22781 v25892 v26803 v22937 v23304 v30470 v30955 v26298 v30549 v30549 v36836 v27\
    082 v31050 v36882 v37945"

/-- The serialization and relabeling witnesses for row 029 from column 000. -/
noncomputable def Row029From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v24221/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove245 v26438/EN.Certificate.ReplayGluingRows.Block092.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0002.maskMove264 v26616/EN.Certificate.ReplayGluingRows.Block092.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove285 v28253/EN.Certificate.ReplayGluingRows.Bl\
    ock092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove304 v26616/EN.Certificate.ReplayGluin\
    gRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v28253/EN.Certificate.Rep\
    layGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove344 v35162/EN.Certifi\
    cate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove376 v35193/EN\
    .Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove411 v\
    26993/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskM\
    ove445 v36790/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    03.maskMove471 v30990/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0003.maskMove494 v37890/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0004.maskMove514 v30990/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0004.maskMove540 v37890/EN.Certificate.ReplayGluingRows.Block092.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0004.maskMove559 v38016/EN.Certificate.ReplayGluingRows.Block092\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove590 v43665/EN.Certificate.ReplayGluingRows.\
    Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove623;v24214/EN.Certificate.ReplayGlu\
    ingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove246 v26430/EN.Certificate.R\
    eplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove265 v26608/EN.Certi\
    ficate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove285 v28251/\
    EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove30\
    4 v26599/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove326 v28209/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove344 v35151/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove378 v35182/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove413 v26985/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove445 v36781/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove472 v30984/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove494 v37883/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove514 v30977/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove540 v37875/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove559 v38012/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove592 v436\
    60/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    625;v24224/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove246 v26442/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove265 v26623/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove285 v28254/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove304 v26622/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove326 v28233/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove344 v35158/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove379 v35189/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove414 v26997/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove444 v36794/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove472 v30994/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove495 v3\
    7895/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve515 v30995/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove540 v37893/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove559 v38018/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove594 v43667/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove627;v22206/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove249 v22783/EN.Certificate.ReplayGluingRows.Block092.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v25896/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove289 v26808/EN.Certificate.ReplayGlui\
    ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove308 v22938/EN.Certificate.Re\
    playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove330 v23306/EN.Certif\
    icate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove348 v30471/E\
    N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove385 \
    v30957/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move420 v26300/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove449 v30551/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove475 v30555/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove498 v36840/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove520 v27087/EN.Certificate.ReplayGluingRows.Block092.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove544 v31053/EN.Certificate.ReplayGluingRows.Block09\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove563 v36887/EN.Certificate.ReplayGluingRows\
    .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove600 v37949/EN.Certificate.ReplayGl\
    uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove633;v22205/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove249 v22781/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v25892\
    /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove28\
    9 v26803/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove308 v22937/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove330 v23304/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove348 v30470/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove384 v30955/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove419 v26298/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove449 v30549/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove475 v30549/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove498 v36836/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove520 v27082/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove544 v31050/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove563 v368\
    82/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    599 v37945/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove632"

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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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

end EN.Certificate.ReplayGluingRows.Block092.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block092.Rows024From000

open EN.Certificate.ReplayGluingRows.Block092
    EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 030 starting at column 000. -/
noncomputable def Row030From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v24213 v26429 v26598 v28208 v26598 v28208 v35148 v35179 v26984 v\
    36780 v30976 v37874 v30976 v37874 v38011 v43659;v24220 v26437 v26606 v28210 v26614 v28232 v351\
    49 v35180 v26991 v36788 v30981 v37880 v30989 v37886 v38015 v43663;v22193 v22768 v25872 v26781 \
    v22927 v23293 v30462 v30946 v26295 v30534 v30538 v36823 v27070 v31034 v36874 v37934;v22192 v22\
    766 v25868 v26776 v22926 v23291 v30459 v30942 v26293 v30532 v30532 v36819 v27065 v31031 v3686\
    6 v37927"

/-- The serialization and relabeling witnesses for row 030 from column 000. -/
noncomputable def Row030From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v24213/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove245 v26429/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove264 v26598/EN.Certificate.ReplayGluingRows.Block092.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove285 v28208/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove304 v26598/EN.Certificate.ReplayGlui\
    ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v28208/EN.Certificate.Re\
    playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove344 v35148/EN.Certif\
    icate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove376 v35179/E\
    N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove411 \
    v26984/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move445 v36780/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove471 v30976/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove494 v37874/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove514 v30976/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove540 v37874/EN.Certificate.ReplayGluingRows.Block092.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove559 v38011/EN.Certificate.ReplayGluingRows.Block09\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove590 v43659/EN.Certificate.ReplayGluingRows\
    .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove623;v24220/EN.Certificate.ReplayGl\
    uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove245 v26437/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove264 v26606/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove285 v28210\
    /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove30\
    4 v26614/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove326 v28232/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove344 v35149/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove377 v35180/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove412 v26991/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove444 v36788/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove471 v30981/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove495 v37880/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove515 v30989/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove540 v37886/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove559 v38015/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove593 v436\
    63/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    626;v22193/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove249 v22768/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove269 v25872/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove289 v26781/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove308 v22927/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove330 v23293/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove348 v30462/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove384 v30946/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove419 v26295/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove449 v30534/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove475 v30538/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove498 v3\
    6823/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve520 v27070/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove544 v31034/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove563 v36874/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove599 v37934/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove632;v22192/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove249 v22766/EN.Certificate.ReplayGluingRows.Block092.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v25868/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove289 v26776/EN.Certificate.ReplayGlui\
    ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove308 v22926/EN.Certificate.Re\
    playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove330 v23291/EN.Certif\
    icate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove348 v30459/E\
    N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove384 \
    v30942/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move419 v26293/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove449 v30532/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove475 v30532/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove498 v36819/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove520 v27065/EN.Certificate.ReplayGluingRows.Block092.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove544 v31031/EN.Certificate.ReplayGluingRows.Block09\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove563 v36866/EN.Certificate.ReplayGluingRows\
    .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove599 v37927/EN.Certificate.ReplayGl\
    uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove632"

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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v24236 v26458 v26650 v28234 v26650 v28234 v35155 v35186 v27013 \
    v36814 v31015 v37913 v31015 v37913 v38026 v43675;v22215 v22797 v25911 v26830 v22947 v23319 v30\
    478 v30968 v26310 v30566 v30583 v36853 v27105 v31076 v36895 v37963;v22210 v22786 v25895 v2680\
    7 v22941 v23308 v30471 v30957 v26301 v30553 v30556 v36838 v27085 v31055 v36883 v37947"

/-- The serialization and relabeling witnesses for row 031 from column 000. -/
noncomputable def Row031From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v24236/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove245 v26458/EN.Certificate.ReplayGluingRows.Block092.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0002.maskMove264 v26650/EN.Certificate.ReplayGluingRows.Block092\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove285 v28234/EN.Certificate.ReplayGluingRows.\
    Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove304 v26650/EN.Certificate.ReplayGlu\
    ingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v28234/EN.Certificate.R\
    eplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove344 v35155/EN.Certi\
    ficate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove376 v35186/\
    EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove41\
    1 v27013/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove445 v36814/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove471 v31015/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove495 v37913/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove515 v31015/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove541 v37913/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove560 v38026/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove595 v43675/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove628;v22215/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove249 v22797/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v25911/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove289 v268\
    30/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    308 v22947/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove330 v23319/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove348 v30478/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove386 v30968/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove421 v26310/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove449 v30566/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove475 v30583/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove498 v36853/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove520 v27105/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove544 v31076/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove563 v36895/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove599 v3\
    7963/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve632;v22210/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove249 v22786/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove269 v25895/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove289 v26807/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove308 v22941/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove331 v23308/EN.Certificate.ReplayGluingRows.Block092.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove349 v30471/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove386 v30957/EN.Certificate.ReplayGlui\
    ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove421 v26301/EN.Certificate.Re\
    playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove450 v30553/EN.Certif\
    icate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove475 v30556/E\
    N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove498 \
    v36838/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move520 v27085/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove544 v31055/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove563 v36883/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove599 v37947/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove632"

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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template43
      (Row031From000Witnesses[(indexAfter (n := 34) 31 (indexFromSlice (0 : Fin ((3 + 15) / 16))
        ⟨0, by decide⟩)).val]?.getD [])
      (Row031From000[(indexAfter (n := 34) 31 (indexFromSlice (0 : Fin ((3 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row031From000Slice0Cell1 : Row031From000Claim (indexAfter (n := 34) 31 (indexFromSlice
    (0 : Fin ((3 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 31) (Row031From000Column (indexAfter
    (n := 34) 31 (indexFromSlice (0 : Fin ((3 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template44
      (Row031From000Witnesses[(indexAfter (n := 34) 31 (indexFromSlice (0 : Fin ((3 + 15) / 16))
        ⟨1, by decide⟩)).val]?.getD [])
      (Row031From000[(indexAfter (n := 34) 31 (indexFromSlice (0 : Fin ((3 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row031From000Slice0Cell2 : Row031From000Claim (indexAfter (n := 34) 31 (indexFromSlice
    (0 : Fin ((3 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 31) (Row031From000Column (indexAfter
    (n := 34) 31 (indexFromSlice (0 : Fin ((3 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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

end EN.Certificate.ReplayGluingRows.Block092.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block092.Rows032From000

open EN.Certificate.ReplayGluingRows.Block092
    EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 032 starting at column 000. -/
noncomputable def Row032From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v18273 v18705 v19191 v19719 v19191 v19719 v20881 v21025 v2572\
    3 v25955 v26271 v26975 v26271 v26975 v30394 v30862;v18269 v18698 v19179 v19701 v19182 v19704 v\
    20873 v21014 v25715 v25943 v26256 v26951 v26260 v26953 v30384 v30848"

/-- The serialization and relabeling witnesses for row 032 from column 000. -/
noncomputable def Row032From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v18273/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove250 v18705/EN.Certificate.ReplayGluingRows.Block092.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 v19191/EN.Certificate.ReplayGluingRows.Block09\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove290 v19719/EN.Certificate.ReplayGluingRows\
    .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove309 v19191/EN.Certificate.ReplayGl\
    uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove332 v19719/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove350 v20881/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove387 v21025\
    /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove42\
    2 v25723/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove451 v25955/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove476 v26271/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove499 v26975/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove521 v26271/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove545 v26975/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove564 v30394/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove601 v30862/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove634;v18269/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove250 v18698/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 v19179/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove290 v197\
    01/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    309 v19182/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove332 v19704/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove350 v20873/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove387 v21014/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove422 v25715/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove451 v25943/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove476 v26256/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove499 v26951/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove521 v26260/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove545 v26953/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove564 v30384/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove601 v3\
    0848/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve634"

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
  have h : checkedMarkGluingCellOK block root (blockIndex 32) (Row032From000Column (indexAfter
    (n := 34) 32 (indexFromSlice (0 : Fin ((2 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template45
      (Row032From000Witnesses[(indexAfter (n := 34) 32 (indexFromSlice (0 : Fin ((2 + 15) / 16))
        ⟨0, by decide⟩)).val]?.getD [])
      (Row032From000[(indexAfter (n := 34) 32 (indexFromSlice (0 : Fin ((2 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row032From000Slice0Cell1 : Row032From000Claim (indexAfter (n := 34) 32 (indexFromSlice
    (0 : Fin ((2 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 32) (Row032From000Column (indexAfter
    (n := 34) 32 (indexFromSlice (0 : Fin ((2 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template45
      (Row032From000Witnesses[(indexAfter (n := 34) 32 (indexFromSlice (0 : Fin ((2 + 15) / 16))
        ⟨1, by decide⟩)).val]?.getD [])
      (Row032From000[(indexAfter (n := 34) 32 (indexFromSlice (0 : Fin ((2 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v18268 v18696 v19177 v19698 v19177 v19698 v20871 v21011 v2571\
    3 v25940 v26254 v26947 v26254 v26947 v30382 v30845"

/-- The serialization and relabeling witnesses for row 033 from column 000. -/
noncomputable def Row033From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v18268/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove250 v18696/EN.Certificate.ReplayGluingRows.Block092.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 v19177/EN.Certificate.ReplayGluingRows.Block0\
    92.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove290 v19698/EN.Certificate.ReplayGluingRow\
    s.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove309 v19177/EN.Certificate.ReplayG\
    luingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove332 v19698/EN.Certificate\
    .ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove350 v20871/EN.Cer\
    tificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove387 v2101\
    1/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove4\
    22 v25713/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.m\
    askMove451 v25940/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0003.maskMove476 v26254/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0003.maskMove499 v26947/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0004.maskMove521 v26254/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0004.maskMove545 v26947/EN.Certificate.ReplayGluingRows.Block092.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0004.maskMove564 v30382/EN.Certificate.ReplayGluingRows.Bloc\
    k092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove601 v30845/EN.Certificate.ReplayGluingR\
    ows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove634"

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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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

end EN.Certificate.ReplayGluingRows.Block092.Rows032From000
end
