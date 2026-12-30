/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.RowLiteral
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block059.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Targets
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000

public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000




public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0000

public import LeanPool.ErdosNesetril.Certificate.ReplayGluingTemplateBridge
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Replay.Keys.P071
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P034

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block075.Rows008From000

open EN.Certificate.ReplayGluingRows.Block075
    EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 012 starting at column 000. -/
noncomputable def Row012From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;v24236 v26458 v26650 v28234 v26650 v28234 v35155 v35186 v27013 v36814 v31015 v3791\
    3 v31015 v37913 v38026 v43675;v09596 v09977 v12777 v13086;v22173 v22263 v24909 v24964 v22351 v\
    22429 v25436 v25465 v28461 v28692 v34933 v34975 v28516 v28758 v35201 v35232;v09555 v09956 v127\
    88 v13097;v22151 v22241 v24905 v24960 v22333 v22411 v25434 v25463 v28436 v28667 v34931 v34973 \
    v28491 v28733 v35199 v35230;v09589 v09970 v12770 v13079;v22158 v22248 v24906 v24961 v22339 v22\
    417 v25432 v25461 v28444 v28675 v34930 v34972 v28499 v28741 v35198 v35229;v22164 v22254 v2490\
    7 v24962 v22344 v22422 v25435 v25464 v28451 v28682 v34931 v34973 v28506 v28748 v35199 v35230;v\
    12585 v12732 v12997 v13356;v22218 v22318 v25385 v25421 v22390 v22477 v25520 v25578 v28571 v288\
    24 v35278 v35329 v28637 v28902 v35380 v35441;v12544 v12638 v12867 v13182;v22188 v22279 v25368 \
    v25404 v22363 v22442 v25485 v25543 v28537 v28780 v35253 v35304 v28603 v28858 v35355 v35416;v12\
    562 v12702 v12921 v13280;v22196 v22296 v25376 v25412 v22372 v22459 v25495 v25553 v28546 v2879\
    9 v35267 v35318 v28612 v28877 v35369 v35430;v12581 v12727 v12953 v13312;v22203 v22303 v25382 v\
    25418 v22378 v22465 v25502 v25560 v28554 v28807 v35260 v35311 v28620 v28885 v35362 v35423;v222\
    09 v22309 v25383 v25419 v22383 v22470 v25508 v25566 v28561 v28814 v35267 v35318 v28627 v28892 \
    v35369 v35430;v23661 v23720 v32629 v32761 v23797 v23865 v32890 v33006 v33326 v33570 v39169 v39\
    325 v33426 v33726 v39494 v39676;v23661 v23720 v32624 v32756 v23797 v23865 v32886 v33002 v3332\
    0 v33565 v39163 v39319 v33421 v33721 v39488 v39670;v23653 v23702 v32594 v32726 v23782 v23850 v\
    32860 v32976 v33311 v33535 v39139 v39295 v33391 v33691 v39464 v39646;v23660 v23710 v32611 v327\
    43 v23789 v23857 v32875 v32991 v33325 v33552 v39148 v39304 v33408 v33708 v39473 v39655;v23660 \
    v23710 v32603 v32735 v23789 v23857 v32868 v32984 v33319 v33544 v39129 v39285 v33400 v33700 v39\
    454 v39636"

/-- Consecutive entries of Row012From000Witnesses, part 0. -/
noncomputable def Row012From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;v24236/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMov\
    es.P\
    art0001.maskMove198 v26458/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove221 v26650/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove238 v28234/EN.Certificate.ReplayGluingRows.Block075.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove259 v26650/EN.Certificate.ReplayGluingRows.Block075.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 v28234/EN.Certificate.ReplayGluingRows.Blo\
    ck075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove302 v35155/EN.Certificate.ReplayGluing\
    Rows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove324 v35186/EN.Certificate.Repl\
    ayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove373 v27013/EN.Certific\
    ate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove423 v36814/EN.\
    Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove441 v3\
    1015/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve458 v37913/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove474 v31015/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove490 v37913/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove504 v38026/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove520 v43675/EN.Certificate.ReplayGluingRows.Block075.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove552;v09596/EN.Certificate.ReplayGluingRows.Block075.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove38 v09977/EN.Certificate.ReplayGluingRows.Bl\
    ock075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove47 v12777/EN.Certificate.ReplayGluing\
    Rows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove99 v13086/EN.Certificate.Repla\
    yGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove189;v22173/EN.Certifica\
    te.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove200 v22263/EN.C\
    ertificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove223 v24\
    909/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMov\
    e239 v24964/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002\
    .maskMove260 v22351/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0002.maskMove280 v22429/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0002.maskMove304 v25436/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0002.maskMove329 v25465/EN.Certificate.ReplayGluingRows.Block075.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0002.maskMove378 v28461/EN.Certificate.ReplayGluingRows.Block075.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove424 v28692/EN.Certificate.ReplayGluingRows.Bl\
    ock075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove443 v34933/EN.Certificate.ReplayGluin\
    gRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove459 v34975/EN.Certificate.Rep\
    layGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove475 v28516/EN.Certifi\
    cate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove491 v28758/EN\
    .Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove505 v\
    35201/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskM\
    ove523 v35232/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    04.maskMove555;v09555/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0000.maskMove37 v09956/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove47 v12788/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove99 v13097/EN.Certificate.ReplayGluingRows.Block075.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove189;v22151/EN.Certificate.ReplayGluingRows.Block075.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove200 v22241/EN.Certificate.ReplayGluingRows.Blo\
    ck075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove223 v24905/EN.Certificate.ReplayGluing\
    Rows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove239 v24960/EN.Certificate.Repl\
    ayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove260 v22333/EN.Certific\
    ate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove279 v22411/EN.\
    Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove303 v2\
    5434/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve327 v25463/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove376 v28436/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove424 v28667/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove443 v34931/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove459 v34973/EN.Certificate.ReplayGluingRows.Block075.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove475 v28491/EN.Certificate.ReplayGluingRows.Block075.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove491 v28733/EN.Certificate.ReplayGluingRows.B\
    lock075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove505 v35199/EN.Certificate.ReplayGlui\
    ngRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove523 v35230/EN.Certificate.Re\
    playGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove555;v09589/EN.Certif\
    icate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove38 v09970/EN\
    .Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove47 v1\
    2770/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve99 v13079/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001\
    .maskMove189;v22158/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove200 v22248/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove223 v24906/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove239 v24961/EN.Certificate.ReplayGluingRows.Block075.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0002.maskMove260 v22339/EN.Certificate.ReplayGluingRows.Block075.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v22417/EN.Certificate.ReplayGluingRows.Bl\
    ock075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove304 v25432/EN.Certificate.ReplayGluin\
    gRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove329 v25461/EN.Certificate.Rep\
    layGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove378 v28444/EN.Certifi\
    cate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove424 v28675/EN\
    .Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove443 v\
    34930/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskM\
    ove459 v34972/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    03.maskMove475 v28499/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0003.maskMove491 v28741/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0003.maskMove505 v35198/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0004.maskMove523 v35229/EN.Certificate.ReplayGluingRows.Block075.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0004.maskMove555;v22164/EN.Certificate.ReplayGluingRows.Block075\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove200 v22254/EN.Certificate.ReplayGluingRows.\
    Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove223 v24907/EN.Certificate.ReplayGlu\
    ingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove239 v24962/EN.Certificate.R\
    eplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove260 v22344/EN.Certi\
    ficate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v22422/\
    EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove30\
    4 v25435/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove329 v25464/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove378 v28451/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove424 v28682/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove443 v34931/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove460 v34973/EN.Certificate.ReplayGluingRows.Block075.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove476 v28506/EN.Certificate.ReplayGluingRows.Block\
    075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove491 v28748/EN.Certificate.ReplayGluingRo\
    ws.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove505 v35199/EN.Certificate.Replay\
    GluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove524 v35230/EN.Certificat\
    e.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove556;v12585/EN.Ce\
    rtificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove42 v1273\
    2/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove4\
    9 v12997/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove101 v13356/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove191;v22218/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove201 v22318/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove224 v25385/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove241 v25421/EN.Certificate.ReplayGluingRows.Block075.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v22390/EN.Certificate.ReplayGluingRows.Block\
    075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove282 v22477/EN.Certificate.ReplayGluingRo\
    ws.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove306 v25520/EN.Certificate.Replay\
    GluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove331 v25578/EN.Certificat\
    e.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove380 v28571/EN.Ce\
    rtificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove425 v288\
    24/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    444 v35278/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove461 v35329/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove477 v28637/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove492 v28902/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove506 v35380/EN.Certificate.ReplayGluingRows.Block075.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove525 v35441/EN.Certificate.ReplayGluingRows.Block075.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove557;v12544/EN.Certificate.ReplayGluingRows.Blo\
    ck075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove40 v12638/EN.Certificate.ReplayGluingR\
    ows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove48 v12867/EN.Certificate.Replay\
    GluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove101 v13182/EN.Certificat\
    e.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove191;v22188/EN.Ce\
    rtificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove201 v222\
    79/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    224 v25368/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove240 v25404/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove261 v22363/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove282 v22442/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove306 v25485/EN.Certificate.ReplayGluingRows.Block075.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove331 v25543/EN.Certificate.ReplayGluingRows.Block075.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove380 v28537/EN.Certificate.ReplayGluingRows.Blo\
    ck075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove425 v28780/EN.Certificate.ReplayGluing\
    Rows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove444 v35253/EN.Certificate.Repl\
    ayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove461 v35304/EN.Certific\
    ate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove477 v28603/EN.\
    Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove492 v2\
    8858/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve506 v35355/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove525 v35416/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove557;v12562/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove41 v12702/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove48 v12921/EN.Certificate.ReplayGluingRows.Block075.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove100 v13280/EN.Certificate.ReplayGluingRows.Block075.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove190;v22196/EN.Certificate.ReplayGluingRows.Blo\
    ck075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove201 v22296/EN.Certificate.ReplayGluing\
    Rows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove224 v25376/EN.Certificate.Repl\
    ayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove240 v25412/EN.Certific\
    ate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove261 v22372/EN.\
    Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v2\
    2459/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve305 v25495/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove330 v25553/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove379 v28546/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove425 v28799/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove444 v35267/EN.Certificate.ReplayGluingRows.Block075.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove461 v35318/EN.Certificate.ReplayGluingRows.Block075.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove477 v28612/EN.Certificate.ReplayGluingRows.B\
    lock075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove492 v28877/EN.Certificate.ReplayGlui\
    ngRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove506 v35369/EN.Certificate.Re\
    playGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove525 v35430/EN.Certif\
    icate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove557;v12581/E\
    N.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove42 v\
    12727/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove49 v12953/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove101 v13312/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove191;v22203/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove201 v22303/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove224 v25382/EN.Certificate.ReplayGluingRows.Block075.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v25418/EN.Certificate.ReplayGluingRows.Block075.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove261 v22378/EN.Certificate.ReplayGluingRows.B\
    lock075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove282 v22465/EN.Certificate.ReplayGlui\
    ngRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove306 v25502/EN.Certificate.Re\
    playGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove331 v25560/EN.Certif\
    icate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove380 v28554/E\
    N.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove425 \
    v28807/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move444 v35260/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove461 v35311/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove477 v28620/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove492 v28885/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove506 v35362/EN.Certificate.ReplayGluingRows.Block075.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove525 v35423/EN.Certificate.ReplayGluingRows.Block07\
    5.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove557"

/-- Consecutive entries of Row012From000Witnesses, part 1. -/
noncomputable def Row012From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v22209/EN.Certificate.ReplayGluingRows\
    .Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove201 v22309/EN.Certificate.ReplayGl\
    uingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove224 v25383/EN.Certificate.\
    ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v25419/EN.Cert\
    ificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v22383\
    /EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove28\
    2 v22470/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove306 v25508/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove331 v25566/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove380 v28561/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove425 v28814/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove444 v35267/EN.Certificate.ReplayGluingRows.Block075.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove462 v35318/EN.Certificate.ReplayGluingRows.Block\
    075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove478 v28627/EN.Certificate.ReplayGluingRo\
    ws.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove492 v28892/EN.Certificate.Replay\
    GluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove506 v35369/EN.Certificat\
    e.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove526 v35430/EN.Ce\
    rtificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove558;v236\
    61/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    202 v23720/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove225 v32629/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove242 v32761/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove263 v23797/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove285 v23865/EN.Certificate.ReplayGluingRows.Block075.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove309 v32890/EN.Certificate.ReplayGluingRows.Block075.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove333 v33006/EN.Certificate.ReplayGluingRows.Blo\
    ck075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v33326/EN.Certificate.ReplayGluing\
    Rows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove426 v33570/EN.Certificate.Repl\
    ayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove445 v39169/EN.Certific\
    ate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove463 v39325/EN.\
    Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove479 v3\
    3426/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve493 v33726/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove507 v39494/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove527 v39676/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove559;v23661/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove203 v23720/EN.Certificate.ReplayGluingRows.Block075.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v32624/EN.Certificate.ReplayGluingRows.Block075.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v32756/EN.Certificate.ReplayGluingRows.B\
    lock075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove263 v23797/EN.Certificate.ReplayGlui\
    ngRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove286 v23865/EN.Certificate.Re\
    playGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove310 v32886/EN.Certif\
    icate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove333 v33002/E\
    N.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 \
    v33320/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move426 v33565/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove445 v39163/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove463 v39319/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove479 v33421/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove493 v33721/EN.Certificate.ReplayGluingRows.Block075.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove507 v39488/EN.Certificate.ReplayGluingRows.Block07\
    5.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove527 v39670/EN.Certificate.ReplayGluingRows\
    .Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove559;v23653/EN.Certificate.ReplayGl\
    uingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove204 v23702/EN.Certificate.\
    ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove225 v32594/EN.Cert\
    ificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v32726\
    /EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove26\
    3 v23782/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove283 v23850/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove307 v32860/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove332 v32976/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove381 v33311/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove427 v33535/EN.Certificate.ReplayGluingRows.Block075.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove445 v39139/EN.Certificate.ReplayGluingRows.Block\
    075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove463 v39295/EN.Certificate.ReplayGluingRo\
    ws.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove479 v33391/EN.Certificate.Replay\
    GluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove493 v33691/EN.Certificat\
    e.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove507 v39464/EN.Ce\
    rtificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove527 v396\
    46/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    559;v23660/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove204 v23710/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove225 v32611/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove242 v32743/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove263 v23789/EN.Certificate.ReplayGluingRows.Block075.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove285 v23857/EN.Certificate.ReplayGluingRows.Block075.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove309 v32875/EN.Certificate.ReplayGluingRows.Blo\
    ck075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove333 v32991/EN.Certificate.ReplayGluing\
    Rows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v33325/EN.Certificate.Repl\
    ayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove427 v33552/EN.Certific\
    ate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove445 v39148/EN.\
    Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove463 v3\
    9304/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve479 v33408/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove493 v33708/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove507 v39473/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove527 v39655/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove559;v23660/EN.Certificate.ReplayGluingRows.Block075.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove205 v23710/EN.Certificate.ReplayGluingRows.Block075.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v32603/EN.Certificate.ReplayGluingRows.B\
    lock075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v32735/EN.Certificate.ReplayGlui\
    ngRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove263 v23789/EN.Certificate.Re\
    playGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove286 v23857/EN.Certif\
    icate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove310 v32868/E\
    N.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove333 \
    v32984/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move382 v33319/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove427 v33544/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove445 v39129/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove463 v39285/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove479 v33400/EN.Certificate.ReplayGluingRows.Block075.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove493 v33700/EN.Certificate.ReplayGluingRows.Block07\
    5.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove507 v39454/EN.Certificate.ReplayGluingRows\
    .Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove527 v39636/EN.Certificate.ReplayGl\
    uingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove559"

/-- The serialization and relabeling witnesses for row 012 from column 000. -/
noncomputable def Row012From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  Row012From000WitnessesChunk0 ++ Row012From000WitnessesChunk1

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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
    ";;;;;;;;;;;;;v01378 v02159;v05047 v05392 v07473 v07563;v01396 v02194;v05034 v05329 v07467 v075\
    57;v01317 v02078;v05004 v05252 v07436 v07526;v05053 v05357 v07467 v07557;v02729 v03073;v05669 \
    v05813 v07865 v08065;v02747 v03019;v05606 v05778 v07779 v07979;v02693 v02997;v05571 v05770 v07\
    820 v08020;v02598 v02900;v05529 v05730 v07747 v07947;v05634 v05794 v07820 v08020;v09759 v1003\
    5 v10958 v11070;v09786 v10042 v10964 v11075;v09771 v09972 v10969 v11063;v09748 v09895 v10941 v\
    11038;v09782 v09937 v10951 v11045"

/-- The serialization and relabeling witnesses for row 013 from column 000. -/
noncomputable def Row013From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;v01378/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskM\
      oves.Part0000.maskMove11 v02159/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657c\
      aa4c1b7.MaskMoves.Part0000.maskMove27;v05047/EN.Certificate.ReplayGluingRows.Block075.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove69 v05392/EN.Certificate.ReplayGluingRow\
      s.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove89 v07473/EN.Certificate.Re\
      playGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove126 v07563/EN.\
      Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
      167;v01396/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0000.maskMove12 v02194/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.\
      MaskMoves.Part0000.maskMove28;v05034/EN.Certificate.ReplayGluingRows.Block075.SharedRows\
      b657caa4c1b7.MaskMoves.Part0000.maskMove68 v05329/EN.Certificate.ReplayGluingRows.Block0\
      75.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove89 v07467/EN.Certificate.ReplayGlui\
      ngRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove126 v07557/EN.Certific\
      ate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove167;v013\
      17/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
      skMove12 v02078/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMove\
      s.Part0000.maskMove28;v05004/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0000.maskMove69 v05252/EN.Certificate.ReplayGluingRows.Block075.Share\
      dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove89 v07436/EN.Certificate.ReplayGluingRows.B\
      lock075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove126 v07526/EN.Certificate.Repl\
      ayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove167;v05053/EN.Ce\
      rtificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove6\
      9 v05357/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      000.maskMove89 v07467/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Ma\
      skMoves.Part0001.maskMove128 v07557/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb\
      657caa4c1b7.MaskMoves.Part0001.maskMove169;v02729/EN.Certificate.ReplayGluingRows.Block0\
      75.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove15 v03073/EN.Certificate.ReplayGlui\
      ngRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove32;v05669/EN.Certifica\
      te.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove71 v05813\
      /EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
      Move92 v07865/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.\
      Part0001.maskMove131 v08065/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c\
      1b7.MaskMoves.Part0001.maskMove172;v02747/EN.Certificate.ReplayGluingRows.Block075.Share\
      dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove15 v03019/EN.Certificate.ReplayGluingRows.B\
      lock075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove31;v05606/EN.Certificate.Repla\
      yGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove71 v05778/EN.Cert\
      ificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove91 v\
      07779/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001\
      .maskMove131 v07979/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Mask\
      Moves.Part0001.maskMove172;v02693/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb65\
      7caa4c1b7.MaskMoves.Part0000.maskMove16 v02997/EN.Certificate.ReplayGluingRows.Block075.\
      SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove32;v05571/EN.Certificate.ReplayGluingR\
      ows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove71 v05770/EN.Certificate.\
      ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove92 v07820/EN\
      .Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMov\
      e131 v08020/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Pa\
      rt0001.maskMove172;v02598/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b\
      7.MaskMoves.Part0000.maskMove15 v02900/EN.Certificate.ReplayGluingRows.Block075.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0000.maskMove32;v05529/EN.Certificate.ReplayGluingRows.Bloc\
      k075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove71 v05730/EN.Certificate.ReplayGl\
      uingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove92 v07747/EN.Certifi\
      cate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove131 v07\
      947/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
      askMove172;v05634/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMo\
      ves.Part0000.maskMove71 v05794/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0000.maskMove92 v07820/EN.Certificate.ReplayGluingRows.Block075.Sha\
      redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove132 v08020/EN.Certificate.ReplayGluingRow\
      s.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove173;v09759/EN.Certificate.R\
      eplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove76 v10035/EN.\
      Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
      95 v10958/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part\
      0001.maskMove145 v11070/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.\
      MaskMoves.Part0001.maskMove182;v09786/EN.Certificate.ReplayGluingRows.Block075.SharedRow\
      sb657caa4c1b7.MaskMoves.Part0000.maskMove76 v10042/EN.Certificate.ReplayGluingRows.Block\
      075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove95 v10964/EN.Certificate.ReplayGlu\
      ingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove147 v11075/EN.Certifi\
      cate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove182;v09\
      771/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
      askMove76 v09972/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMov\
      es.Part0000.maskMove95 v10969/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa\
      4c1b7.MaskMoves.Part0001.maskMove145 v11063/EN.Certificate.ReplayGluingRows.Block075.Sha\
      redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove182;v09748/EN.Certificate.ReplayGluingRow\
      s.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove76 v09895/EN.Certificate.Re\
      playGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove95 v10941/EN.C\
      ertificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove1\
      45 v11038/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part\
      0001.maskMove182;v09782/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.\
      MaskMoves.Part0000.maskMove76 v09937/EN.Certificate.ReplayGluingRows.Block075.SharedRows\
      b657caa4c1b7.MaskMoves.Part0000.maskMove95 v10951/EN.Certificate.ReplayGluingRows.Block0\
      75.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove147 v11045/EN.Certificate.ReplayGlu\
      ingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove184"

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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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

end EN.Certificate.ReplayGluingRows.Block075.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block075.Rows008From000

open EN.Certificate.ReplayGluingRows.Block075
    EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 014 starting at column 000. -/
noncomputable def Row014From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;v16874 v16895 v17079 v17110 v17079 v17110 v17526 v17541 v24645 v24672 v2479\
      8 v24853 v24798 v24853 v25330 v25359;v05058 v05399 v07468 v07558;v16870 v16891 v17078 v1\
      7109 v17068 v17099 v17525 v17540 v24643 v24670 v24796 v24851 v24784 v24839 v25328 v25357\
      \x3bv05022 v05378 v07437 v07527;v16865 v16886 v17075 v17106 v17061 v17092 v17520 v17535 \
      v24633 v24660 v24789 v24844 v24763 v24818 v25316 v25345;v16873 v16894 v17078 v17109 v170\
      72 v17103 v17525 v17540 v24639 v24666 v24793 v24848 v24778 v24833 v25324 v25353;v06401 v\
      06653 v07866 v08066;v16968 v17013 v17351 v17390 v17196 v17235 v17591 v17622 v24928 v2498\
      3 v25390 v25426 v25015 v25053 v25525 v25583;v06380 v06632 v07780 v07980;v16947 v16992 v1\
      7347 v17386 v17178 v17217 v17578 v17609 v24908 v24963 v25384 v25420 v25003 v25041 v2550\
      4 v25562;v06394 v06646 v07821 v08021;v16953 v16998 v17350 v17389 v17185 v17224 v17584 v1\
      7615 v24914 v24969 v25388 v25424 v25007 v25045 v25510 v25568;v06359 v06611 v07748 v07948\
      \x3bv16940 v16985 v17344 v17383 v17172 v17211 v17573 v17604 v24893 v24948 v25370 v25406 \
      v24994 v25032 v25487 v25545;v16958 v17003 v17350 v17389 v17189 v17228 v17584 v17615 v249\
      01 v24956 v25378 v25414 v25002 v25040 v25497 v25555;v19050 v19095 v19223 v19257 v20233 v\
      20272 v20669 v20688 v27780 v27867 v27811 v27933 v29753 v29819 v29941 v29987;v19051 v1909\
      6 v19224 v19258 v20234 v20273 v20670 v20689 v27771 v27857 v27802 v27923 v29750 v29816 v2\
      9938 v29984;v19048 v19093 v19222 v19256 v20223 v20262 v20668 v20687 v27781 v27866 v2781\
      2 v27932 v29732 v29798 v29935 v29981;v19041 v19086 v19219 v19253 v20210 v20249 v20662 v2\
      0681 v27779 v27864 v27810 v27930 v29717 v29783 v29923 v29969;v19045 v19090 v19220 v1925\
      4 v20216 v20255 v20663 v20682 v27764 v27852 v27795 v27918 v29708 v29774 v29914 v29960"

/-- Consecutive entries of Row014From000Witnesses, part 0. -/
noncomputable def Row014From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;v16874/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskM\
    oves\
    .Part0001.maskMove206 v16895/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove227 v17079/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove243 v17110/EN.Certificate.ReplayGluingRows.Block075.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove264 v17079/EN.Certificate.ReplayGluingRows.Block075.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove287 v17110/EN.Certificate.ReplayGluingRows.B\
    lock075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove311 v17526/EN.Certificate.ReplayGlui\
    ngRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove334 v17541/EN.Certificate.Re\
    playGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v24645/EN.Certif\
    icate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove428 v24672/E\
    N.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove446 \
    v24798/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move464 v24853/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove480 v24798/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove494 v24853/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove508 v25330/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove528 v25359/EN.Certificate.ReplayGluingRows.Block075.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove560;v05058/EN.Certificate.ReplayGluingRows.Block07\
    5.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove43 v05399/EN.Certificate.ReplayGluingRows.\
    Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove50 v07468/EN.Certificate.ReplayGlui\
    ngRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove102 v07558/EN.Certificate.Re\
    playGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove192;v16870/EN.Certif\
    icate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove207 v16891/E\
    N.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove228 \
    v17078/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move243 v17109/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove264 v17068/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove287 v17099/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove311 v17525/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove336 v17540/EN.Certificate.ReplayGluingRows.Block075.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove385 v24643/EN.Certificate.ReplayGluingRows.Block07\
    5.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v24670/EN.Certificate.ReplayGluingRows\
    .Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove447 v24796/EN.Certificate.ReplayGl\
    uingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove464 v24851/EN.Certificate.\
    ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove480 v24784/EN.Cert\
    ificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove494 v24839\
    /EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove50\
    8 v25328/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove530 v25357/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove562;v05022/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove43 v05378/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove50 v07437/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove102 v07527/EN.Certificate.ReplayGluingRows.Block075.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove192;v16865/EN.Certificate.ReplayGluingRows.Block07\
    5.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove207 v16886/EN.Certificate.ReplayGluingRows\
    .Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove228 v17075/EN.Certificate.ReplayGl\
    uingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v17106/EN.Certificate.\
    ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove264 v17061/EN.Cert\
    ificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove287 v17092\
    /EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove31\
    1 v17520/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove336 v17535/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove385 v24633/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove429 v24660/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove447 v24789/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove464 v24844/EN.Certificate.ReplayGluingRows.Block075.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove480 v24763/EN.Certificate.ReplayGluingRows.Block\
    075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove494 v24818/EN.Certificate.ReplayGluingRo\
    ws.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove508 v25316/EN.Certificate.Replay\
    GluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove530 v25345/EN.Certificat\
    e.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove562;v16873/EN.Ce\
    rtificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove207 v168\
    94/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    228 v17078/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove244 v17109/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove265 v17072/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove287 v17103/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove311 v17525/EN.Certificate.ReplayGluingRows.Block075.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove338 v17540/EN.Certificate.ReplayGluingRows.Block075.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove387 v24639/EN.Certificate.ReplayGluingRows.Blo\
    ck075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v24666/EN.Certificate.ReplayGluing\
    Rows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove447 v24793/EN.Certificate.Repl\
    ayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove464 v24848/EN.Certific\
    ate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove480 v24778/EN.\
    Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove494 v2\
    4833/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve508 v25324/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove531 v25353/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove563;v06401/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove44 v06653/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove51 v07866/EN.Certificate.ReplayGluingRows.Block075.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove103 v08066/EN.Certificate.ReplayGluingRows.Block075.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove193;v16968/EN.Certificate.ReplayGluingRows.Blo\
    ck075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove208 v17013/EN.Certificate.ReplayGluing\
    Rows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v17351/EN.Certificate.Repl\
    ayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove245 v17390/EN.Certific\
    ate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove266 v17196/EN.\
    Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove289 v1\
    7235/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve313 v17591/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove340 v17622/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove389 v24928/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove430 v24983/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove448 v25390/EN.Certificate.ReplayGluingRows.Block075.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove466 v25426/EN.Certificate.ReplayGluingRows.Block075.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove482 v25015/EN.Certificate.ReplayGluingRows.B\
    lock075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove496 v25053/EN.Certificate.ReplayGlui\
    ngRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove510 v25525/EN.Certificate.Re\
    playGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove532 v25583/EN.Certif\
    icate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove564;v06380/E\
    N.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove44 v\
    06632/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove51 v07780/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove103 v07980/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove193;v16947/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove208 v16992/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove229 v17347/EN.Certificate.ReplayGluingRows.Block075.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove245 v17386/EN.Certificate.ReplayGluingRows.Block075.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove266 v17178/EN.Certificate.ReplayGluingRows.B\
    lock075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove289 v17217/EN.Certificate.ReplayGlui\
    ngRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove313 v17578/EN.Certificate.Re\
    playGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v17609/EN.Certif\
    icate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v24908/E\
    N.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove430 \
    v24963/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move448 v25384/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove466 v25420/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove482 v25003/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove495 v25041/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove509 v25504/EN.Certificate.ReplayGluingRows.Block075.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove532 v25562/EN.Certificate.ReplayGluingRows.Block07\
    5.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove564;v06394/EN.Certificate.ReplayGluingRows\
    .Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove44 v06646/EN.Certificate.ReplayGlu\
    ingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove51 v07821/EN.Certificate.Re\
    playGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove103 v08021/EN.Certif\
    icate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove193;v16953/E\
    N.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove208 \
    v16998/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move229 v17350/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove245 v17389/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove266 v17185/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove289 v17224/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove313 v17584/EN.Certificate.ReplayGluingRows.Block075.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v17615/EN.Certificate.ReplayGluingRows.Block07\
    5.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v24914/EN.Certificate.ReplayGluingRows\
    .Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove430 v24969/EN.Certificate.ReplayGl\
    uingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove448 v25388/EN.Certificate.\
    ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove466 v25424/EN.Cert\
    ificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove482 v25007\
    /EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove49\
    6 v25045/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove510 v25510/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove532 v25568/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove564;v06359/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove44 v06611/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove51 v07748/EN.Certificate.ReplayGluingRows.Block075.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove103 v07948/EN.Certificate.ReplayGluingRows.Block07\
    5.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove193;v16940/EN.Certificate.ReplayGluingRows\
    .Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove208 v16985/EN.Certificate.ReplayGl\
    uingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v17344/EN.Certificate.\
    ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove245 v17383/EN.Cert\
    ificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove266 v17172\
    /EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove28\
    9 v17211/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove313 v17573/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove340 v17604/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove389 v24893/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove430 v24948/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove448 v25370/EN.Certificate.ReplayGluingRows.Block075.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove466 v25406/EN.Certificate.ReplayGluingRows.Block\
    075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove482 v24994/EN.Certificate.ReplayGluingRo\
    ws.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove496 v25032/EN.Certificate.Replay\
    GluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove510 v25487/EN.Certificat\
    e.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove532 v25545/EN.Ce\
    rtificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove564;v169\
    58/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    208 v17003/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove229 v17350/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove246 v17389/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove267 v17189/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove289 v17228/EN.Certificate.ReplayGluingRows.Block075.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove313 v17584/EN.Certificate.ReplayGluingRows.Block075.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove342 v17615/EN.Certificate.ReplayGluingRows.Blo\
    ck075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove391 v24901/EN.Certificate.ReplayGluing\
    Rows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove430 v24956/EN.Certificate.Repl\
    ayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove448 v25378/EN.Certific\
    ate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove466 v25414/EN.\
    Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove482 v2\
    5002/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve496 v25040/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove510 v25497/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove533 v25555/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove565"

/-- Consecutive entries of Row014From000Witnesses, part 1. -/
noncomputable def Row014From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v19050/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove213 v19095/EN.Certificate.ReplayGluingRows.Block075.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v19223/EN.Certificate.ReplayGluingRows.Block075.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v19257/EN.Certificate.ReplayGluingRows.B\
    lock075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v20233/EN.Certificate.ReplayGlui\
    ngRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v20272/EN.Certificate.Re\
    playGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 v20669/EN.Certif\
    icate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove353 v20688/E\
    N.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove402 \
    v27780/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move436 v27867/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove453 v27811/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove470 v27933/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove485 v29753/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove499 v29819/EN.Certificate.ReplayGluingRows.Block075.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove513 v29941/EN.Certificate.ReplayGluingRows.Block07\
    5.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove542 v29987/EN.Certificate.ReplayGluingRows\
    .Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove574;v19051/EN.Certificate.ReplayGl\
    uingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove213 v19096/EN.Certificate.\
    ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v19224/EN.Cert\
    ificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v19258\
    /EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove27\
    2 v20234/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove294 v20273/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove318 v20670/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove353 v20689/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove402 v27771/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove436 v27857/EN.Certificate.ReplayGluingRows.Block075.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v27802/EN.Certificate.ReplayGluingRows.Block\
    075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove470 v27923/EN.Certificate.ReplayGluingRo\
    ws.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove485 v29750/EN.Certificate.Replay\
    GluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove499 v29816/EN.Certificat\
    e.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove513 v29938/EN.Ce\
    rtificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove542 v299\
    84/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    574;v19048/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove213 v19093/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove234 v19222/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove251 v19256/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove272 v20223/EN.Certificate.ReplayGluingRows.Block075.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove294 v20262/EN.Certificate.ReplayGluingRows.Block075.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 v20668/EN.Certificate.ReplayGluingRows.Blo\
    ck075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove354 v20687/EN.Certificate.ReplayGluing\
    Rows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove403 v27781/EN.Certificate.Repl\
    ayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove435 v27866/EN.Certific\
    ate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v27812/EN.\
    Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove469 v2\
    7932/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve485 v29732/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove499 v29798/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove513 v29935/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove543 v29981/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove575;v19041/EN.Certificate.ReplayGluingRows.Block075.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove213 v19086/EN.Certificate.ReplayGluingRows.Block075.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v19219/EN.Certificate.ReplayGluingRows.B\
    lock075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v19253/EN.Certificate.ReplayGlui\
    ngRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v20210/EN.Certificate.Re\
    playGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v20249/EN.Certif\
    icate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 v20662/E\
    N.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove354 \
    v20681/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move403 v27779/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove436 v27864/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove453 v27810/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove470 v27930/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove485 v29717/EN.Certificate.ReplayGluingRows.Block075.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove499 v29783/EN.Certificate.ReplayGluingRows.Block07\
    5.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove513 v29923/EN.Certificate.ReplayGluingRows\
    .Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove543 v29969/EN.Certificate.ReplayGl\
    uingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove575;v19045/EN.Certificate.\
    ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove213 v19090/EN.Cert\
    ificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v19220\
    /EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove25\
    2 v19254/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove273 v20216/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove294 v20255/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove318 v20663/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove356 v20682/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove405 v27764/EN.Certificate.ReplayGluingRows.Block075.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove436 v27852/EN.Certificate.ReplayGluingRows.Block\
    075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v27795/EN.Certificate.ReplayGluingRo\
    ws.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove470 v27918/EN.Certificate.Replay\
    GluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove485 v29708/EN.Certificat\
    e.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove499 v29774/EN.Ce\
    rtificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove513 v299\
    14/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    543 v29960/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove575"

/-- The serialization and relabeling witnesses for row 014 from column 000. -/
noncomputable def Row014From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  Row014From000WitnessesChunk0 ++ Row014From000WitnessesChunk1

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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
    ";;;;;;;;;;;;;;;v01436 v02270;v05041 v05336 v07456 v07546;v01359 v02141;v05010 v05259 v07430 v0\
    7520;v05059 v05364 v07461 v07551;v02763 v03087;v05676 v05819 v07859 v08059;v02769 v02998;v0561\
    3 v05771 v07773 v07973;v02714 v03018;v05578 v05777 v07806 v08006;v02616 v02921;v05536 v05737 v\
    07741 v07941;v05641 v05795 v07813 v08013;v09775 v10021 v10970 v11064;v09797 v10028 v10970 v110\
    64;v09789 v09965 v10966 v11057;v09755 v09888 v10954 v11031;v09779 v09930 v10954 v11031"

/-- The serialization and relabeling witnesses for row 015 from column 000. -/
noncomputable def Row015From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;v01436/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0000.maskMove11 v02270/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove27;v05041/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove68 v05336/EN.Certificate.ReplayGluingRows.Block075.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove89 v07456/EN.Certificate.ReplayGluingRows.Block075.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove126 v07546/EN.Certificate.ReplayGluingRows.Bloc\
    k075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove167;v01359/EN.Certificate.ReplayGluingR\
    ows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove12 v02141/EN.Certificate.Replay\
    GluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove28;v05010/EN.Certificate\
    .ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove69 v05259/EN.Cert\
    ificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove89 v07430/\
    EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove12\
    6 v07520/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove167;v05059/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove68 v05364/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove89 v07461/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove128 v07551/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove169;v02763/EN.Certificate.ReplayGluingRows.Block075.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove15 v03087/EN.Certificate.ReplayGluingRows.Block075\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove32;v05676/EN.Certificate.ReplayGluingRows.B\
    lock075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove71 v05819/EN.Certificate.ReplayGluin\
    gRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove92 v07859/EN.Certificate.Repl\
    ayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove131 v08059/EN.Certific\
    ate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove172;v02769/EN.\
    Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove16 v02\
    998/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
    e31;v05613/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove71 v05771/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove91 v07773/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove131 v07973/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove172;v02714/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove16 v03018/EN.Certificate.ReplayGluingRows.Block075.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove32;v05578/EN.Certificate.ReplayGluingRows.Block07\
    5.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove71 v05777/EN.Certificate.ReplayGluingRows.\
    Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove92 v07806/EN.Certificate.ReplayGlui\
    ngRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove131 v08006/EN.Certificate.Re\
    playGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove172;v02616/EN.Certif\
    icate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove15 v02921/EN\
    .Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove32;v0\
    5536/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve71 v05737/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove92 v07741/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove131 v07941/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove172;v05641/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove71 v05795/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove91 v07813/EN.Certificate.ReplayGluingRows.Block075.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove132 v08013/EN.Certificate.ReplayGluingRows.Block\
    075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove173;v09775/EN.Certificate.ReplayGluingRo\
    ws.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove76 v10021/EN.Certificate.ReplayG\
    luingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove95 v10970/EN.Certificate.\
    ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove144 v11064/EN.Cert\
    ificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove181;v09797\
    /EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove7\
    6 v10028/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove95 v10970/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0001.maskMove146 v11064/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0001.maskMove183;v09789/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove74 v09965/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove95 v10966/EN.Certificate.ReplayGluingRows.Block075.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove141 v11057/EN.Certificate.ReplayGluingRows.Block075\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove182;v09755/EN.Certificate.ReplayGluingRows.\
    Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove76 v09888/EN.Certificate.ReplayGlui\
    ngRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove95 v10954/EN.Certificate.Rep\
    layGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove141 v11031/EN.Certifi\
    cate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove182;v09779/EN\
    .Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove75 v0\
    9930/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve95 v10954/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001\
    .maskMove143 v11031/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove184"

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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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

end EN.Certificate.ReplayGluingRows.Block075.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block075.Rows016From000

open EN.Certificate.ReplayGluingRows.Block075
    EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 016 starting at column 000. -/
noncomputable def Row016From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;v16868 v16889 v17066 v17097 v17066 v17097 v17523 v17538 v24642 v24669 v24\
      783 v24838 v24783 v24838 v25327 v25356;v05028 v05322 v07431 v07521;v16863 v16884 v17065 \
      v17096 v17060 v17091 v17519 v17534 v24632 v24659 v24781 v24836 v24762 v24817 v25315 v253\
      44;v16869 v16890 v17067 v17098 v17071 v17102 v17524 v17539 v24638 v24665 v24782 v24837 v\
      24777 v24832 v25323 v25352;v06296 v06548 v07860 v08060;v16965 v17010 v17335 v17374 v1719\
      5 v17234 v17590 v17621 v24926 v24981 v25389 v25425 v25014 v25052 v25523 v25581;v06282 v0\
      6534 v07774 v07974;v16945 v16990 v17332 v17371 v17177 v17216 v17577 v17608 v24907 v2496\
      2 v25383 v25419 v25001 v25039 v25503 v25561;v06289 v06541 v07807 v08007;v16951 v16996 v1\
      7333 v17372 v17183 v17222 v17582 v17613 v24913 v24968 v25387 v25423 v25006 v25044 v2550\
      9 v25567;v06275 v06527 v07742 v07942;v16938 v16983 v17331 v17370 v17171 v17210 v17572 v1\
      7603 v24892 v24947 v25369 v25405 v24993 v25031 v25486 v25544;v16956 v17001 v17334 v1737\
      3 v17188 v17227 v17583 v17614 v24900 v24955 v25377 v25413 v25001 v25039 v25496 v25554;v1\
      9030 v19075 v19211 v19245 v20231 v20270 v20668 v20687 v27772 v27839 v27803 v27905 v2974\
      7 v29813 v29935 v29981;v19031 v19076 v19211 v19245 v20232 v20271 v20668 v20687 v27768 v2\
      7835 v27799 v27901 v29745 v29811 v29933 v29979;v19029 v19074 v19210 v19244 v20221 v2026\
      0 v20666 v20685 v27771 v27838 v27802 v27904 v29729 v29795 v29932 v29978;v19027 v19072 v1\
      9209 v19243 v20209 v20248 v20661 v20680 v27770 v27837 v27801 v27903 v29714 v29780 v2992\
      0 v29966;v19028 v19073 v19209 v19243 v20215 v20254 v20661 v20680 v27761 v27834 v27792 v2\
      7900 v29705 v29771 v29911 v29957"

/-- Consecutive entries of Row016From000Witnesses, part 0. -/
noncomputable def Row016From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;;;v16868/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Mas\
    kMov\
    es.Part0001.maskMove206 v16889/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove227 v17066/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove243 v17097/EN.Certificate.ReplayGluingRows.Block075.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove264 v17066/EN.Certificate.ReplayGluingRows.Block07\
    5.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove287 v17097/EN.Certificate.ReplayGluingRows\
    .Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove311 v17523/EN.Certificate.ReplayGl\
    uingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove334 v17538/EN.Certificate.\
    ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v24642/EN.Cert\
    ificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove428 v24669\
    /EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove44\
    6 v24783/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove464 v24838/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove480 v24783/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove494 v24838/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove508 v25327/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove528 v25356/EN.Certificate.ReplayGluingRows.Block075.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove560;v05028/EN.Certificate.ReplayGluingRows.Block\
    075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove43 v05322/EN.Certificate.ReplayGluingRow\
    s.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove50 v07431/EN.Certificate.ReplayGl\
    uingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove102 v07521/EN.Certificate.\
    ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove192;v16863/EN.Cert\
    ificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove207 v16884\
    /EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove22\
    8 v17065/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove243 v17096/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove264 v17060/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove287 v17091/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove311 v17519/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove336 v17534/EN.Certificate.ReplayGluingRows.Block075.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove385 v24632/EN.Certificate.ReplayGluingRows.Block\
    075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v24659/EN.Certificate.ReplayGluingRo\
    ws.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove447 v24781/EN.Certificate.Replay\
    GluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove464 v24836/EN.Certificat\
    e.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove480 v24762/EN.Ce\
    rtificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove494 v248\
    17/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    508 v25315/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove530 v25344/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove562;v16869/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove206 v16890/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove227 v17067/EN.Certificate.ReplayGluingRows.Block075.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove243 v17098/EN.Certificate.ReplayGluingRows.Block075.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove264 v17071/EN.Certificate.ReplayGluingRows.Blo\
    ck075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove287 v17102/EN.Certificate.ReplayGluing\
    Rows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove311 v17524/EN.Certificate.Repl\
    ayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove335 v17539/EN.Certific\
    ate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove384 v24638/EN.\
    Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v2\
    4665/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve447 v24782/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove464 v24837/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove480 v24777/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove494 v24832/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove508 v25323/EN.Certificate.ReplayGluingRows.Block075.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove531 v25352/EN.Certificate.ReplayGluingRows.Block075.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove563;v06296/EN.Certificate.ReplayGluingRows.B\
    lock075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove44 v06548/EN.Certificate.ReplayGluin\
    gRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove51 v07860/EN.Certificate.Repl\
    ayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove103 v08060/EN.Certific\
    ate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove193;v16965/EN.\
    Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove208 v1\
    7010/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve229 v17335/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove245 v17374/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove266 v17195/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove289 v17234/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove313 v17590/EN.Certificate.ReplayGluingRows.Block075.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v17621/EN.Certificate.ReplayGluingRows.Block075.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v24926/EN.Certificate.ReplayGluingRows.B\
    lock075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove430 v24981/EN.Certificate.ReplayGlui\
    ngRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove448 v25389/EN.Certificate.Re\
    playGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove465 v25425/EN.Certif\
    icate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove481 v25014/E\
    N.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove496 \
    v25052/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move510 v25523/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove532 v25581/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove564;v06282/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove44 v06534/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0000.maskMove51 v07774/EN.Certificate.ReplayGluingRows.Block075.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0000.maskMove103 v07974/EN.Certificate.ReplayGluingRows.Block075.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove193;v16945/EN.Certificate.ReplayGluingRows.B\
    lock075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove208 v16990/EN.Certificate.ReplayGlui\
    ngRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v17332/EN.Certificate.Re\
    playGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove245 v17371/EN.Certif\
    icate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove266 v17177/E\
    N.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove289 \
    v17216/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move313 v17577/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove340 v17608/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove389 v24907/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove430 v24962/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove448 v25383/EN.Certificate.ReplayGluingRows.Block075.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove466 v25419/EN.Certificate.ReplayGluingRows.Block07\
    5.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove482 v25001/EN.Certificate.ReplayGluingRows\
    .Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove495 v25039/EN.Certificate.ReplayGl\
    uingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove509 v25503/EN.Certificate.\
    ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove532 v25561/EN.Cert\
    ificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove564;v06289\
    /EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove4\
    4 v06541/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove51 v07807/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove103 v08007/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0001.maskMove193;v16951/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove208 v16996/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove229 v17333/EN.Certificate.ReplayGluingRows.Block075.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove245 v17372/EN.Certificate.ReplayGluingRows.Block0\
    75.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove266 v17183/EN.Certificate.ReplayGluingRow\
    s.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove289 v17222/EN.Certificate.ReplayG\
    luingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove313 v17582/EN.Certificate\
    .ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v17613/EN.Cer\
    tificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v2491\
    3/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove4\
    30 v24968/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.m\
    askMove448 v25387/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0003.maskMove465 v25423/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0003.maskMove481 v25006/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0003.maskMove496 v25044/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0003.maskMove510 v25509/EN.Certificate.ReplayGluingRows.Block075.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0004.maskMove532 v25567/EN.Certificate.ReplayGluingRows.Bloc\
    k075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove564;v06275/EN.Certificate.ReplayGluingR\
    ows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove44 v06527/EN.Certificate.Replay\
    GluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove51 v07742/EN.Certificate\
    .ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove103 v07942/EN.Cer\
    tificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove193;v1693\
    8/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove2\
    08 v16983/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove229 v17331/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0001.maskMove245 v17370/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0002.maskMove266 v17171/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0002.maskMove289 v17210/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0002.maskMove313 v17572/EN.Certificate.ReplayGluingRows.Block075.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v17603/EN.Certificate.ReplayGluingRows.Bloc\
    k075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v24892/EN.Certificate.ReplayGluingR\
    ows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove430 v24947/EN.Certificate.Repla\
    yGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove448 v25369/EN.Certifica\
    te.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove466 v25405/EN.C\
    ertificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove482 v24\
    993/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMov\
    e496 v25031/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003\
    .maskMove510 v25486/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0004.maskMove532 v25544/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0004.maskMove564;v16956/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove208 v17001/EN.Certificate.ReplayGluingRows.Block075.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0001.maskMove229 v17334/EN.Certificate.ReplayGluingRows.Block075.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove245 v17373/EN.Certificate.ReplayGluingRows.Bl\
    ock075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove266 v17188/EN.Certificate.ReplayGluin\
    gRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove289 v17227/EN.Certificate.Rep\
    layGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove313 v17583/EN.Certifi\
    cate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove342 v17614/EN\
    .Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove391 v\
    24900/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskM\
    ove430 v24955/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    03.maskMove448 v25377/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0003.maskMove466 v25413/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0003.maskMove482 v25001/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0003.maskMove496 v25039/EN.Certificate.ReplayGluingRows.Block075.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0003.maskMove510 v25496/EN.Certificate.ReplayGluingRows.Block075\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove533 v25554/EN.Certificate.ReplayGluingRows.\
    Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove565;v19030/EN.Certificate.ReplayGlu\
    ingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove213 v19075/EN.Certificate.R\
    eplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v19211/EN.Certi\
    ficate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v19245/\
    EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove27\
    2 v20231/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove294 v20270/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove318 v20668/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove353 v20687/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove402 v27772/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove435 v27839/EN.Certificate.ReplayGluingRows.Block075.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v27803/EN.Certificate.ReplayGluingRows.Block\
    075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove469 v27905/EN.Certificate.ReplayGluingRo\
    ws.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove485 v29747/EN.Certificate.Replay\
    GluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove499 v29813/EN.Certificat\
    e.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove513 v29935/EN.Ce\
    rtificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove542 v299\
    81/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    574"

/-- Consecutive entries of Row016From000Witnesses, part 1. -/
noncomputable def Row016From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v19031/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove213 v19076/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove234 v19211/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove252 v19245/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove273 v20232/EN.Certificate.ReplayGluingRows.Block075.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove294 v20271/EN.Certificate.ReplayGluingRows.Block075.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 v20668/EN.Certificate.ReplayGluingRows.Blo\
    ck075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove355 v20687/EN.Certificate.ReplayGluing\
    Rows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove404 v27768/EN.Certificate.Repl\
    ayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove435 v27835/EN.Certific\
    ate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v27799/EN.\
    Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove469 v2\
    7901/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve485 v29745/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove499 v29811/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove513 v29933/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove542 v29979/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove574;v19029/EN.Certificate.ReplayGluingRows.Block075.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove213 v19074/EN.Certificate.ReplayGluingRows.Block075.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v19210/EN.Certificate.ReplayGluingRows.B\
    lock075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v19244/EN.Certificate.ReplayGlui\
    ngRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v20221/EN.Certificate.Re\
    playGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v20260/EN.Certif\
    icate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 v20666/E\
    N.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove353 \
    v20685/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move402 v27771/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove435 v27838/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove453 v27802/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove469 v27904/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove485 v29729/EN.Certificate.ReplayGluingRows.Block075.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove499 v29795/EN.Certificate.ReplayGluingRows.Block07\
    5.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove513 v29932/EN.Certificate.ReplayGluingRows\
    .Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove542 v29978/EN.Certificate.ReplayGl\
    uingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove574;v19027/EN.Certificate.\
    ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove213 v19072/EN.Cert\
    ificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v19209\
    /EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove25\
    1 v19243/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove272 v20209/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove294 v20248/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove318 v20661/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove354 v20680/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove403 v27770/EN.Certificate.ReplayGluingRows.Block075.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove435 v27837/EN.Certificate.ReplayGluingRows.Block\
    075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v27801/EN.Certificate.ReplayGluingRo\
    ws.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove469 v27903/EN.Certificate.Replay\
    GluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove485 v29714/EN.Certificat\
    e.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove499 v29780/EN.Ce\
    rtificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove513 v299\
    20/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    543 v29966/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove575;v19028/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove213 v19073/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove234 v19209/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove252 v19243/EN.Certificate.ReplayGluingRows.Block075.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove273 v20215/EN.Certificate.ReplayGluingRows.Block075.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v20254/EN.Certificate.ReplayGluingRows.Blo\
    ck075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 v20661/EN.Certificate.ReplayGluing\
    Rows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove356 v20680/EN.Certificate.Repl\
    ayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove405 v27761/EN.Certific\
    ate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove436 v27834/EN.\
    Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v2\
    7792/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve470 v27900/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove485 v29705/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove499 v29771/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove513 v29911/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove543 v29957/EN.Certificate.ReplayGluingRows.Block075.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove575"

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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
    ";;;;;;;;;;;;;;;;;v01299 v02059;v04997 v05245 v07424 v07514;v05033 v05350 v07431 v07521;v0\
      2653 v03052;v05655 v05806 v07839 v08039;v02687 v02977;v05599 v05764 v07766 v07966;v0267\
      1 v02976;v05564 v05763 v07799 v07999;v02577 v02879;v05522 v05723 v07734 v07934;v05627 v0\
      5788 v07799 v07999;v09766 v10000 v10942 v11039;v09776 v10007 v10952 v11046;v09783 v0995\
      8 v10955 v11032;v09749 v09881 v10935 v11020;v09772 v09923 v10948 v11025"

/-- The serialization and relabeling witnesses for row 017 from column 000. -/
noncomputable def Row017From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;v01299/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove11 v02059/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove27;v04997/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0000.maskMove69 v05245/EN.Certificate.ReplayGluingRows.Block075.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0000.maskMove89 v07424/EN.Certificate.ReplayGluingRows.Block075.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove126 v07514/EN.Certificate.ReplayGluingRows.Bl\
    ock075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove167;v05033/EN.Certificate.ReplayGluin\
    gRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove69 v05350/EN.Certificate.Repl\
    ayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove89 v07431/EN.Certifica\
    te.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove127 v07521/EN.C\
    ertificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove168;v02\
    653/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
    e15 v03052/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove32;v05655/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove71 v05806/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove92 v07839/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove131 v08039/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove172;v02687/EN.Certificate.ReplayGluingRows.Block075.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove15 v02977/EN.Certificate.ReplayGluingRows.Block07\
    5.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove31;v05599/EN.Certificate.ReplayGluingRows.\
    Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove71 v05764/EN.Certificate.ReplayGlui\
    ngRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove91 v07766/EN.Certificate.Rep\
    layGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove131 v07966/EN.Certifi\
    cate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove172;v02671/EN\
    .Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove15 v0\
    2976/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve32;v05564/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove71 v05763/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove92 v07799/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0001.maskMove131 v07999/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0001.maskMove172;v02577/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove15 v02879/EN.Certificate.ReplayGluingRows.Block075.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove32;v05522/EN.Certificate.ReplayGluingRows.Block0\
    75.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove71 v05723/EN.Certificate.ReplayGluingRows\
    .Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove92 v07734/EN.Certificate.ReplayGlu\
    ingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove131 v07934/EN.Certificate.R\
    eplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove172;v05627/EN.Certi\
    ficate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove71 v05788/E\
    N.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove92 v\
    07799/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
    ove132 v07999/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove173;v09766/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0000.maskMove76 v10000/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove95 v10942/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove144 v11039/EN.Certificate.ReplayGluingRows.Block075.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0001.maskMove181;v09776/EN.Certificate.ReplayGluingRows.Block075.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove77 v10007/EN.Certificate.ReplayGluingRows.Blo\
    ck075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove95 v10952/EN.Certificate.ReplayGluingR\
    ows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove144 v11046/EN.Certificate.Repla\
    yGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove181;v09783/EN.Certifica\
    te.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove77 v09958/EN.Ce\
    rtificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove95 v1095\
    5/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove1\
    40 v11032/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove181;v09749/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove77 v09881/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove95 v10935/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove145 v11020/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove182;v09772/EN.Certificate.ReplayGluingRows.Block075.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove77 v09923/EN.Certificate.ReplayGluingRows.Block07\
    5.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove95 v10948/EN.Certificate.ReplayGluingRows.\
    Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove147 v11025/EN.Certificate.ReplayGlu\
    ingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove184"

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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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

end EN.Certificate.ReplayGluingRows.Block075.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block075.Rows016From000

open EN.Certificate.ReplayGluingRows.Block075
    EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 018 starting at column 000. -/
noncomputable def Row018From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;v16862 v16883 v17059 v17090 v17059 v17090 v17518 v17533 v24630 v24657 v2476\
    0 v24815 v24760 v24815 v25313 v25342;v16864 v16885 v17060 v17091 v17070 v17101 v17519 v17534 v\
    24631 v24658 v24761 v24816 v24775 v24830 v25314 v25343;v06254 v06506 v07840 v08040;v16962 v170\
    07 v17327 v17366 v17192 v17231 v17587 v17618 v24919 v24974 v25379 v25415 v25011 v25049 v25515 \
    v25573;v06240 v06492 v07767 v07967;v16944 v16989 v17325 v17364 v17176 v17215 v17576 v17607 v24\
    905 v24960 v25376 v25412 v25000 v25038 v25501 v25559;v06247 v06499 v07800 v08000;v16950 v1699\
    5 v17326 v17365 v17182 v17221 v17581 v17612 v24911 v24966 v25377 v25413 v25005 v25043 v25507 v\
    25565;v06233 v06485 v07735 v07935;v16937 v16982 v17324 v17363 v17170 v17209 v17571 v17602 v248\
    90 v24945 v25366 v25402 v24991 v25029 v25484 v25542;v16955 v17000 v17326 v17365 v17187 v17226 \
    v17581 v17612 v24898 v24953 v25375 v25411 v24999 v25037 v25493 v25551;v19023 v19068 v19205 v19\
    239 v20227 v20266 v20662 v20681 v27765 v27831 v27796 v27897 v29738 v29804 v29923 v29969;v1902\
    4 v19069 v19206 v19240 v20228 v20267 v20663 v20682 v27761 v27827 v27792 v27893 v29736 v29802 v\
    29921 v29967;v19022 v19067 v19204 v19238 v20220 v20259 v20661 v20680 v27764 v27830 v27795 v278\
    96 v29727 v29793 v29920 v29966;v19020 v19065 v19202 v19236 v20208 v20247 v20659 v20678 v27763 \
    v27829 v27794 v27895 v29712 v29778 v29918 v29964;v19021 v19066 v19203 v19237 v20214 v20253 v20\
    660 v20679 v27760 v27826 v27791 v27892 v29703 v29769 v29909 v29955"

/-- Consecutive entries of Row018From000Witnesses, part 0. -/
noncomputable def Row018From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;;;;;v16862/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.M\
    askM\
    oves.Part0001.maskMove206 v16883/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove227 v17059/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove243 v17090/EN.Certificate.ReplayGluingRows.Block075.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove264 v17059/EN.Certificate.ReplayGluingRows.Block\
    075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove287 v17090/EN.Certificate.ReplayGluingRo\
    ws.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove311 v17518/EN.Certificate.Replay\
    GluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove334 v17533/EN.Certificat\
    e.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v24630/EN.Ce\
    rtificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove428 v246\
    57/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    446 v24760/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove464 v24815/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove480 v24760/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove494 v24815/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove508 v25313/EN.Certificate.ReplayGluingRows.Block075.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove528 v25342/EN.Certificate.ReplayGluingRows.Block075.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove560;v16864/EN.Certificate.ReplayGluingRows.Blo\
    ck075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove206 v16885/EN.Certificate.ReplayGluing\
    Rows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove227 v17060/EN.Certificate.Repl\
    ayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove244 v17091/EN.Certific\
    ate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove265 v17070/EN.\
    Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove287 v1\
    7101/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve311 v17519/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove337 v17534/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove386 v24631/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove428 v24658/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove446 v24761/EN.Certificate.ReplayGluingRows.Block075.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove464 v24816/EN.Certificate.ReplayGluingRows.Block075.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove480 v24775/EN.Certificate.ReplayGluingRows.B\
    lock075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove494 v24830/EN.Certificate.ReplayGlui\
    ngRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove508 v25314/EN.Certificate.Re\
    playGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove529 v25343/EN.Certif\
    icate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove561;v06254/E\
    N.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove44 v\
    06506/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove51 v07840/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove103 v08040/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove193;v16962/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove208 v17007/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove229 v17327/EN.Certificate.ReplayGluingRows.Block075.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove245 v17366/EN.Certificate.ReplayGluingRows.Block075.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove266 v17192/EN.Certificate.ReplayGluingRows.B\
    lock075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove289 v17231/EN.Certificate.ReplayGlui\
    ngRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove313 v17587/EN.Certificate.Re\
    playGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v17618/EN.Certif\
    icate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v24919/E\
    N.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove430 \
    v24974/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move448 v25379/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove465 v25415/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove481 v25011/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove496 v25049/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove510 v25515/EN.Certificate.ReplayGluingRows.Block075.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove532 v25573/EN.Certificate.ReplayGluingRows.Block07\
    5.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove564;v06240/EN.Certificate.ReplayGluingRows\
    .Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove44 v06492/EN.Certificate.ReplayGlu\
    ingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove51 v07767/EN.Certificate.Re\
    playGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove103 v07967/EN.Certif\
    icate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove193;v16944/E\
    N.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove208 \
    v16989/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move229 v17325/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove245 v17364/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove266 v17176/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove289 v17215/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove313 v17576/EN.Certificate.ReplayGluingRows.Block075.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v17607/EN.Certificate.ReplayGluingRows.Block07\
    5.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v24905/EN.Certificate.ReplayGluingRows\
    .Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove430 v24960/EN.Certificate.ReplayGl\
    uingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove448 v25376/EN.Certificate.\
    ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove465 v25412/EN.Cert\
    ificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove481 v25000\
    /EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove49\
    5 v25038/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove509 v25501/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove532 v25559/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove564;v06247/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove44 v06499/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove51 v07800/EN.Certificate.ReplayGluingRows.Block075.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove103 v08000/EN.Certificate.ReplayGluingRows.Block07\
    5.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove193;v16950/EN.Certificate.ReplayGluingRows\
    .Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove208 v16995/EN.Certificate.ReplayGl\
    uingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v17326/EN.Certificate.\
    ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove245 v17365/EN.Cert\
    ificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove266 v17182\
    /EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove28\
    9 v17221/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove313 v17581/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove340 v17612/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove389 v24911/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove430 v24966/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove448 v25377/EN.Certificate.ReplayGluingRows.Block075.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove465 v25413/EN.Certificate.ReplayGluingRows.Block\
    075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove481 v25005/EN.Certificate.ReplayGluingRo\
    ws.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove496 v25043/EN.Certificate.Replay\
    GluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove510 v25507/EN.Certificat\
    e.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove532 v25565/EN.Ce\
    rtificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove564;v062\
    33/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    44 v06485/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove51 v07735/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove103 v07935/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove193;v16937/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove208 v16982/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove229 v17324/EN.Certificate.ReplayGluingRows.Block075.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove245 v17363/EN.Certificate.ReplayGluingRows.Block\
    075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove266 v17170/EN.Certificate.ReplayGluingRo\
    ws.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove289 v17209/EN.Certificate.Replay\
    GluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove313 v17571/EN.Certificat\
    e.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v17602/EN.Ce\
    rtificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v248\
    90/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    430 v24945/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove448 v25366/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove466 v25402/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove482 v24991/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove496 v25029/EN.Certificate.ReplayGluingRows.Block075.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove510 v25484/EN.Certificate.ReplayGluingRows.Block075.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove532 v25542/EN.Certificate.ReplayGluingRows.Blo\
    ck075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove564;v16955/EN.Certificate.ReplayGluing\
    Rows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove208 v17000/EN.Certificate.Repl\
    ayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v17326/EN.Certific\
    ate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove246 v17365/EN.\
    Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v1\
    7187/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve289 v17226/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove313 v17581/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove342 v17612/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove391 v24898/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove430 v24953/EN.Certificate.ReplayGluingRows.Block075.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove448 v25375/EN.Certificate.ReplayGluingRows.Block075.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove465 v25411/EN.Certificate.ReplayGluingRows.B\
    lock075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove481 v24999/EN.Certificate.ReplayGlui\
    ngRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove496 v25037/EN.Certificate.Re\
    playGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove510 v25493/EN.Certif\
    icate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove533 v25551/E\
    N.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove565;\
    v19023/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move213 v19068/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove234 v19205/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove251 v19239/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove272 v20227/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove294 v20266/EN.Certificate.ReplayGluingRows.Block075.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 v20662/EN.Certificate.ReplayGluingRows.Block07\
    5.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove353 v20681/EN.Certificate.ReplayGluingRows\
    .Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove402 v27765/EN.Certificate.ReplayGl\
    uingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove435 v27831/EN.Certificate.\
    ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v27796/EN.Cert\
    ificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove469 v27897\
    /EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove48\
    5 v29738/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove499 v29804/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove513 v29923/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove542 v29969/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove574;v19024/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove213 v19069/EN.Certificate.ReplayGluingRows.Block075.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v19206/EN.Certificate.ReplayGluingRows.Block\
    075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v19240/EN.Certificate.ReplayGluingRo\
    ws.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v20228/EN.Certificate.Replay\
    GluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v20267/EN.Certificat\
    e.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 v20663/EN.Ce\
    rtificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove353 v206\
    82/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    402 v27761/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove435 v27827/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove453 v27792/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove469 v27893/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove485 v29736/EN.Certificate.ReplayGluingRows.Block075.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove499 v29802/EN.Certificate.ReplayGluingRows.Block075.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove513 v29921/EN.Certificate.ReplayGluingRows.Blo\
    ck075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove542 v29967/EN.Certificate.ReplayGluing\
    Rows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove574"

/-- Consecutive entries of Row018From000Witnesses, part 1. -/
noncomputable def Row018From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v19022/EN.Certificate.Repl\
    ayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove213 v19067/EN.Certific\
    ate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v19204/EN.\
    Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v1\
    9238/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve272 v20220/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove294 v20259/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove318 v20661/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove353 v20680/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove402 v27764/EN.Certificate.ReplayGluingRows.Block075.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove435 v27830/EN.Certificate.ReplayGluingRows.Block075.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v27795/EN.Certificate.ReplayGluingRows.B\
    lock075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove469 v27896/EN.Certificate.ReplayGlui\
    ngRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove485 v29727/EN.Certificate.Re\
    playGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove499 v29793/EN.Certif\
    icate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove513 v29920/E\
    N.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove542 \
    v29966/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move574;v19020/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove213 v19065/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove234 v19202/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove251 v19236/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove272 v20208/EN.Certificate.ReplayGluingRows.Block075.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v20247/EN.Certificate.ReplayGluingRows.Block07\
    5.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 v20659/EN.Certificate.ReplayGluingRows\
    .Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove353 v20678/EN.Certificate.ReplayGl\
    uingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove402 v27763/EN.Certificate.\
    ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove435 v27829/EN.Cert\
    ificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v27794\
    /EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove46\
    9 v27895/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove485 v29712/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove499 v29778/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove513 v29918/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove542 v29964/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove574;v19021/EN.Certificate.ReplayGluingRows.Block075.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove213 v19066/EN.Certificate.ReplayGluingRows.Block\
    075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v19203/EN.Certificate.ReplayGluingRo\
    ws.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v19237/EN.Certificate.Replay\
    GluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v20214/EN.Certificat\
    e.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v20253/EN.Ce\
    rtificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 v206\
    60/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    353 v20679/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove402 v27760/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove435 v27826/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove453 v27791/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove469 v27892/EN.Certificate.ReplayGluingRows.Block075.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove485 v29703/EN.Certificate.ReplayGluingRows.Block075.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove499 v29769/EN.Certificate.ReplayGluingRows.Blo\
    ck075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove513 v29909/EN.Certificate.ReplayGluing\
    Rows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove543 v29955/EN.Certificate.Repl\
    ayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove575"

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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
    ";;;;;;;;;;;;;;;;;;;v16872 v16893 v17071 v17102 v17071 v17102 v17524 v17539 v24637 v24664 v2477\
    6 v24831 v24776 v24831 v25322 v25351;v06331 v06583 v07860 v08060;v16967 v17012 v17340 v17379 v\
    17195 v17234 v17590 v17621 v24923 v24978 v25385 v25421 v25012 v25050 v25520 v25578;v06317 v065\
    69 v07774 v07974;v16946 v16991 v17338 v17377 v17177 v17216 v17577 v17608 v24906 v24961 v25382 \
    v25418 v24999 v25037 v25502 v25560;v06324 v06576 v07814 v08014;v16952 v16997 v17339 v17378 v17\
    184 v17223 v17583 v17614 v24912 v24967 v25383 v25419 v25005 v25043 v25508 v25566;v06310 v0656\
    2 v07742 v07942;v16939 v16984 v17337 v17376 v17171 v17210 v17572 v17603 v24891 v24946 v25368 v\
    25404 v24992 v25030 v25485 v25543;v16957 v17002 v17339 v17378 v17188 v17227 v17583 v17614 v248\
    99 v24954 v25376 v25412 v25000 v25038 v25495 v25553;v19036 v19081 v19215 v19249 v20231 v20270 \
    v20668 v20687 v27777 v27846 v27808 v27912 v29743 v29809 v29930 v29976;v19037 v19082 v19215 v19\
    249 v20232 v20271 v20668 v20687 v27769 v27842 v27800 v27908 v29741 v29807 v29928 v29974;v1903\
    5 v19080 v19214 v19248 v20222 v20261 v20667 v20686 v27776 v27845 v27807 v27911 v29728 v29794 v\
    29927 v29973;v19033 v19078 v19213 v19247 v20209 v20248 v20661 v20680 v27775 v27844 v27806 v279\
    10 v29713 v29779 v29919 v29965;v19034 v19079 v19213 v19247 v20215 v20254 v20661 v20680 v27762 \
    v27841 v27793 v27907 v29704 v29770 v29910 v29956"

/-- Consecutive entries of Row019From000Witnesses, part 0. -/
noncomputable def Row019From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;v16872/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.\
    Mask\
    Moves.Part0001.maskMove206 v16893/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0001.maskMove227 v17071/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0001.maskMove244 v17102/EN.Certificate.ReplayGluingRows.Block075.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0002.maskMove265 v17071/EN.Certificate.ReplayGluingRows.Bloc\
    k075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove288 v17102/EN.Certificate.ReplayGluingR\
    ows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove312 v17524/EN.Certificate.Repla\
    yGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove339 v17539/EN.Certifica\
    te.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove388 v24637/EN.C\
    ertificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove428 v24\
    664/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMov\
    e446 v24776/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003\
    .maskMove464 v24831/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0003.maskMove480 v24776/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0003.maskMove494 v24831/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0003.maskMove508 v25322/EN.Certificate.ReplayGluingRows.Block075.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0004.maskMove528 v25351/EN.Certificate.ReplayGluingRows.Block075.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove560;v06331/EN.Certificate.ReplayGluingRows.Bl\
    ock075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove44 v06583/EN.Certificate.ReplayGluing\
    Rows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove51 v07860/EN.Certificate.Repla\
    yGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove104 v08060/EN.Certifica\
    te.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove194;v16967/EN.C\
    ertificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove208 v17\
    012/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMov\
    e229 v17340/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001\
    .maskMove245 v17379/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0002.maskMove266 v17195/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0002.maskMove290 v17234/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0002.maskMove314 v17590/EN.Certificate.ReplayGluingRows.Block075.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0002.maskMove341 v17621/EN.Certificate.ReplayGluingRows.Block075.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove390 v24923/EN.Certificate.ReplayGluingRows.Bl\
    ock075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove430 v24978/EN.Certificate.ReplayGluin\
    gRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove448 v25385/EN.Certificate.Rep\
    layGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove465 v25421/EN.Certifi\
    cate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove481 v25012/EN\
    .Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove495 v\
    25050/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskM\
    ove509 v25520/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    04.maskMove532 v25578/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0004.maskMove564;v06317/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove44 v06569/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove51 v07774/EN.Certificate.ReplayGluingRows.Block075.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove104 v07974/EN.Certificate.ReplayGluingRows.Block075.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove194;v16946/EN.Certificate.ReplayGluingRows.Bl\
    ock075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove208 v16991/EN.Certificate.ReplayGluin\
    gRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v17338/EN.Certificate.Rep\
    layGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove245 v17377/EN.Certifi\
    cate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove266 v17177/EN\
    .Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove290 v\
    17216/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskM\
    ove314 v17577/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    02.maskMove341 v17608/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0003.maskMove390 v24906/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0003.maskMove430 v24961/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0003.maskMove448 v25382/EN.Certificate.ReplayGluingRows.Block075.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0003.maskMove465 v25418/EN.Certificate.ReplayGluingRows.Block075\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove481 v24999/EN.Certificate.ReplayGluingRows.\
    Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove495 v25037/EN.Certificate.ReplayGlu\
    ingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove509 v25502/EN.Certificate.R\
    eplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove532 v25560/EN.Certi\
    ficate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove564;v06324/\
    EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove44 \
    v06576/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move51 v07814/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove103 v08014/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0001.maskMove193;v16952/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0001.maskMove208 v16997/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove229 v17339/EN.Certificate.ReplayGluingRows.Block075.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove245 v17378/EN.Certificate.ReplayGluingRows.Block075\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove266 v17184/EN.Certificate.ReplayGluingRows.\
    Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove289 v17223/EN.Certificate.ReplayGlu\
    ingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove313 v17583/EN.Certificate.R\
    eplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v17614/EN.Certi\
    ficate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v24912/\
    EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove43\
    0 v24967/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove448 v25383/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove465 v25419/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove481 v25005/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove495 v25043/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove509 v25508/EN.Certificate.ReplayGluingRows.Block075.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove532 v25566/EN.Certificate.ReplayGluingRows.Block\
    075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove564;v06310/EN.Certificate.ReplayGluingRo\
    ws.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove44 v06562/EN.Certificate.ReplayG\
    luingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove51 v07742/EN.Certificate.\
    ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove104 v07942/EN.Cert\
    ificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove194;v16939\
    /EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove20\
    8 v16984/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove229 v17337/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove245 v17376/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove266 v17171/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove290 v17210/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove314 v17572/EN.Certificate.ReplayGluingRows.Block075.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove341 v17603/EN.Certificate.ReplayGluingRows.Block\
    075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove390 v24891/EN.Certificate.ReplayGluingRo\
    ws.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove430 v24946/EN.Certificate.Replay\
    GluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove448 v25368/EN.Certificat\
    e.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove466 v25404/EN.Ce\
    rtificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove482 v249\
    92/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    496 v25030/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove510 v25485/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove532 v25543/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove564;v16957/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove208 v17002/EN.Certificate.ReplayGluingRows.Block075.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove229 v17339/EN.Certificate.ReplayGluingRows.Block075.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove246 v17378/EN.Certificate.ReplayGluingRows.Blo\
    ck075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v17188/EN.Certificate.ReplayGluing\
    Rows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove290 v17227/EN.Certificate.Repl\
    ayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v17583/EN.Certific\
    ate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove343 v17614/EN.\
    Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove392 v2\
    4899/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve430 v24954/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove448 v25376/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove466 v25412/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove482 v25000/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove496 v25038/EN.Certificate.ReplayGluingRows.Block075.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove510 v25495/EN.Certificate.ReplayGluingRows.Block075.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove533 v25553/EN.Certificate.ReplayGluingRows.B\
    lock075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove565;v19036/EN.Certificate.ReplayGlui\
    ngRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove213 v19081/EN.Certificate.Re\
    playGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v19215/EN.Certif\
    icate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v19249/E\
    N.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 \
    v20231/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move295 v20270/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove319 v20668/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove357 v20687/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove406 v27777/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove435 v27846/EN.Certificate.ReplayGluingRows.Block075.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v27808/EN.Certificate.ReplayGluingRows.Block07\
    5.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove469 v27912/EN.Certificate.ReplayGluingRows\
    .Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove485 v29743/EN.Certificate.ReplayGl\
    uingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove499 v29809/EN.Certificate.\
    ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove513 v29930/EN.Cert\
    ificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove542 v29976\
    /EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove57\
    4;v19037/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove213 v19082/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove234 v19215/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove252 v19249/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove273 v20232/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove295 v20271/EN.Certificate.ReplayGluingRows.Block075.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove319 v20668/EN.Certificate.ReplayGluingRows.Block\
    075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove359 v20687/EN.Certificate.ReplayGluingRo\
    ws.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove408 v27769/EN.Certificate.Replay\
    GluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove436 v27842/EN.Certificat\
    e.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v27800/EN.Ce\
    rtificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove470 v279\
    08/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    485 v29741/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove499 v29807/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove513 v29928/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove542 v29974/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove574;v19035/EN.Certificate.ReplayGluingRows.Block075.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove213 v19080/EN.Certificate.ReplayGluingRows.Block075.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v19214/EN.Certificate.ReplayGluingRows.Blo\
    ck075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v19248/EN.Certificate.ReplayGluing\
    Rows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v20222/EN.Certificate.Repl\
    ayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v20261/EN.Certific\
    ate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 v20667/EN.\
    Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove357 v2\
    0686/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve406 v27776/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove435 v27845/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove453 v27807/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove469 v27911/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove485 v29728/EN.Certificate.ReplayGluingRows.Block075.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove499 v29794/EN.Certificate.ReplayGluingRows.Block075.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove513 v29927/EN.Certificate.ReplayGluingRows.B\
    lock075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove542 v29973/EN.Certificate.ReplayGlui\
    ngRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove574"

/-- Consecutive entries of Row019From000Witnesses, part 1. -/
noncomputable def Row019From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v19033/EN.Certificate.Re\
    playGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove213 v19078/EN.Certif\
    icate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v19213/E\
    N.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 \
    v19247/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move272 v20209/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove295 v20248/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove319 v20661/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove358 v20680/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove407 v27775/EN.Certificate.ReplayGluingRows.Block075.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove435 v27844/EN.Certificate.ReplayGluingRows.Block07\
    5.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v27806/EN.Certificate.ReplayGluingRows\
    .Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove469 v27910/EN.Certificate.ReplayGl\
    uingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove485 v29713/EN.Certificate.\
    ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove499 v29779/EN.Cert\
    ificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove513 v29919\
    /EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove54\
    3 v29965/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove575;v19034/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove213 v19079/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove234 v19213/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove252 v19247/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove273 v20215/EN.Certificate.ReplayGluingRows.Block075.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 v20254/EN.Certificate.ReplayGluingRows.Block\
    075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove319 v20661/EN.Certificate.ReplayGluingRo\
    ws.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove360 v20680/EN.Certificate.Replay\
    GluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove409 v27762/EN.Certificat\
    e.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove436 v27841/EN.Ce\
    rtificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v277\
    93/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    470 v27907/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove485 v29704/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove499 v29770/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove513 v29910/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove543 v29956/EN.Certificate.ReplayGluingRows.Block075.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove575"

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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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

end EN.Certificate.ReplayGluingRows.Block075.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block075.Rows016From000

open EN.Certificate.ReplayGluingRows.Block075
    EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 020 starting at column 000. -/
noncomputable def Row020From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;v03273 v03519;v06809 v07009 v08136 v08226;v03216 v03462;v06708 v06908 v081\
    05 v08195;v03260 v03506;v06739 v06939 v08131 v08221;v03216 v03462;v06708 v06908 v08105 v08195;\
    v06764 v06964 v08131 v08221;v10377 v10710 v11249 v11474;v10384 v10717 v11255 v11480;v10330 v10\
    612 v11242 v11467;v10297 v10521 v11222 v11447;v10345 v10570 v11229 v11454"

/-- The serialization and relabeling witnesses for row 020 from column 000. -/
noncomputable def Row020From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;v03273/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove17 v03519/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove33;v06809/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove72 v07009/EN.Certificate.ReplayGluingRows.Block075.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove93 v08136/EN.Certificate.ReplayGluingRows.Block07\
    5.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove134 v08226/EN.Certificate.ReplayGluingRows\
    .Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove175;v03216/EN.Certificate.ReplayGl\
    uingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove18 v03462/EN.Certificate.R\
    eplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove34;v06708/EN.Certif\
    icate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove72 v06908/EN\
    .Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove93 v0\
    8105/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve134 v08195/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove175;v03260/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove18 v03506/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove34;v06739/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove72 v06939/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove93 v08131/EN.Certificate.ReplayGluingRows.Block075.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove134 v08221/EN.Certificate.ReplayGluingRows.Block\
    075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove175;v03216/EN.Certificate.ReplayGluingRo\
    ws.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove20 v03462/EN.Certificate.ReplayG\
    luingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove36;v06708/EN.Certificate.\
    ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove73 v06908/EN.Certi\
    ficate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove94 v08105/E\
    N.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove138 \
    v08195/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move179;v06764/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    000.maskMove72 v06964/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0000.maskMove93 v08131/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove136 v08221/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove177;v10377/EN.Certificate.ReplayGluingRows.Block075.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0000.maskMove78 v10710/EN.Certificate.ReplayGluingRows.Block075.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove96 v11249/EN.Certificate.ReplayGluingRows.Blo\
    ck075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove148 v11474/EN.Certificate.ReplayGluing\
    Rows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove185;v10384/EN.Certificate.Repl\
    ayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove78 v10717/EN.Certifica\
    te.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove96 v11255/EN.Ce\
    rtificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove148 v114\
    80/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    185;v10330/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove78 v10612/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove96 v11242/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove148 v11467/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove185;v10297/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove78 v10521/EN.Certificate.ReplayGluingRows.Block075.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove96 v11222/EN.Certificate.ReplayGluingRows.Block07\
    5.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove148 v11447/EN.Certificate.ReplayGluingRows\
    .Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove185;v10345/EN.Certificate.ReplayGl\
    uingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove79 v10570/EN.Certificate.R\
    eplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove96 v11229/EN.Certif\
    icate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove149 v11454/E\
    N.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove186"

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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
    ";;;;;;;;;;;;;;;;;;;;;v17253 v17276 v17417 v17451 v17417 v17451 v17635 v17652 v25450 v25479 v25\
    527 v25585 v25527 v25585 v25599 v25618;v06791 v06991 v08106 v08196;v17244 v17267 v17413 v1744\
    7 v17398 v17432 v17629 v17646 v25437 v25466 v25521 v25579 v25498 v25556 v25594 v25613;v06803 v\
    07003 v08132 v08222;v17249 v17272 v17416 v17450 v17405 v17439 v17634 v17651 v25447 v25476 v255\
    24 v25582 v25511 v25569 v25598 v25617;v06791 v06991 v08106 v08196;v17244 v17267 v17413 v17447 \
    v17398 v17432 v17629 v17646 v25437 v25466 v25521 v25579 v25498 v25556 v25594 v25613;v17252 v17\
    275 v17416 v17450 v17409 v17443 v17634 v17651 v25443 v25472 v25516 v25574 v25505 v25563 v2559\
    5 v25614;v19140 v19195 v19291 v19333 v20499 v20547 v20718 v20755 v27964 v28030 v28030 v28073 v\
    30022 v30065 v30144 v30235;v19141 v19196 v19292 v19334 v20500 v20548 v20719 v20756 v27960 v280\
    27 v28020 v28069 v30021 v30064 v30141 v30232;v19138 v19193 v19290 v19332 v20484 v20532 v20717 \
    v20754 v27963 v28024 v28029 v28072 v30018 v30061 v30138 v30229;v19131 v19186 v19287 v19329 v20\
    469 v20517 v20713 v20750 v27960 v28020 v28027 v28069 v30013 v30056 v30129 v30220;v19135 v1919\
    0 v19288 v19330 v20476 v20524 v20714 v20751 v27955 v28015 v28015 v28064 v29997 v30040 v30123 v\
    30214"

/-- The serialization and relabeling witnesses for row 021 from column 000. -/
noncomputable def Row021From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;v17253/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove209 v17276/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove230 v17417/EN.Certificate.ReplayGluingRows.Block075.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0001.maskMove247 v17451/EN.Certificate.ReplayGluingRows.Block075.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v17417/EN.Certificate.ReplayGluingRows.Bl\
    ock075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v17451/EN.Certificate.ReplayGluin\
    gRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove315 v17635/EN.Certificate.Rep\
    layGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove344 v17652/EN.Certifi\
    cate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove393 v25450/EN\
    .Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove431 v\
    25479/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskM\
    ove449 v25527/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    03.maskMove467 v25585/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0003.maskMove483 v25527/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0003.maskMove497 v25585/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0003.maskMove511 v25599/EN.Certificate.ReplayGluingRows.Block075.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0004.maskMove534 v25618/EN.Certificate.ReplayGluingRows.Block075\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove566;v06791/EN.Certificate.ReplayGluingRows.\
    Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove45 v06991/EN.Certificate.ReplayGlui\
    ngRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove52 v08106/EN.Certificate.Rep\
    layGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove106 v08196/EN.Certifi\
    cate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove196;v17244/EN\
    .Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove210 v\
    17267/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
    ove231 v17413/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove247 v17447/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0002.maskMove268 v17398/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0002.maskMove291 v17432/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0002.maskMove315 v17629/EN.Certificate.ReplayGluingRows.Block075.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0002.maskMove346 v17646/EN.Certificate.ReplayGluingRows.Block075\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove395 v25437/EN.Certificate.ReplayGluingRows.\
    Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove432 v25466/EN.Certificate.ReplayGlu\
    ingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove450 v25521/EN.Certificate.R\
    eplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove467 v25579/EN.Certi\
    ficate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove483 v25498/\
    EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove49\
    7 v25556/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove511 v25594/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove536 v25613/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove568;v06803/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove45 v07003/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove52 v08132/EN.Certificate.ReplayGluingRows.Block075.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove106 v08222/EN.Certificate.ReplayGluingRows.Block07\
    5.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove196;v17249/EN.Certificate.ReplayGluingRows\
    .Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove210 v17272/EN.Certificate.ReplayGl\
    uingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove231 v17416/EN.Certificate.\
    ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove247 v17450/EN.Cert\
    ificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v17405\
    /EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove29\
    1 v17439/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove315 v17634/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove346 v17651/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove395 v25447/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove432 v25476/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove450 v25524/EN.Certificate.ReplayGluingRows.Block075.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove467 v25582/EN.Certificate.ReplayGluingRows.Block\
    075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove483 v25511/EN.Certificate.ReplayGluingRo\
    ws.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove497 v25569/EN.Certificate.Replay\
    GluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove511 v25598/EN.Certificat\
    e.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove536 v25617/EN.Ce\
    rtificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove568;v067\
    91/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    46 v06991/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove53 v08106/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove107 v08196/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove197;v17244/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove212 v17267/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove233 v17413/EN.Certificate.ReplayGluingRows.Block075.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove249 v17447/EN.Certificate.ReplayGluingRows.Block\
    075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 v17398/EN.Certificate.ReplayGluingRo\
    ws.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove293 v17432/EN.Certificate.Replay\
    GluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove317 v17629/EN.Certificat\
    e.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove351 v17646/EN.Ce\
    rtificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove400 v254\
    37/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    434 v25466/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove452 v25521/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove468 v25579/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove484 v25498/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove498 v25556/EN.Certificate.ReplayGluingRows.Block075.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove512 v25594/EN.Certificate.ReplayGluingRows.Block075.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove541 v25613/EN.Certificate.ReplayGluingRows.Blo\
    ck075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove573;v17252/EN.Certificate.ReplayGluing\
    Rows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove210 v17275/EN.Certificate.Repl\
    ayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove231 v17416/EN.Certific\
    ate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v17450/EN.\
    Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v1\
    7409/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve291 v17443/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove315 v17634/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove348 v17651/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove397 v25443/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove432 v25472/EN.Certificate.ReplayGluingRows.Block075.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove450 v25516/EN.Certificate.ReplayGluingRows.Block075.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove467 v25574/EN.Certificate.ReplayGluingRows.B\
    lock075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove483 v25505/EN.Certificate.ReplayGlui\
    ngRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove497 v25563/EN.Certificate.Re\
    playGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove511 v25595/EN.Certif\
    icate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove538 v25614/E\
    N.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove570;\
    v19140/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move214 v19195/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove235 v19291/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove253 v19333/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove274 v20499/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove296 v20547/EN.Certificate.ReplayGluingRows.Block075.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove320 v20718/EN.Certificate.ReplayGluingRows.Block07\
    5.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove361 v20755/EN.Certificate.ReplayGluingRows\
    .Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove410 v27964/EN.Certificate.ReplayGl\
    uingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove437 v28030/EN.Certificate.\
    ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove454 v28030/EN.Cert\
    ificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove471 v28073\
    /EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove48\
    6 v30022/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove500 v30065/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove514 v30144/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove544 v30235/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove576;v19141/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove214 v19196/EN.Certificate.ReplayGluingRows.Block075.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v19292/EN.Certificate.ReplayGluingRows.Block\
    075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v19334/EN.Certificate.ReplayGluingRo\
    ws.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v20500/EN.Certificate.Replay\
    GluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove296 v20548/EN.Certificat\
    e.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove320 v20719/EN.Ce\
    rtificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove361 v207\
    56/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    410 v27960/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove438 v28027/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove454 v28020/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove471 v28069/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove487 v30021/EN.Certificate.ReplayGluingRows.Block075.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove500 v30064/EN.Certificate.ReplayGluingRows.Block075.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove514 v30141/EN.Certificate.ReplayGluingRows.Blo\
    ck075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove544 v30232/EN.Certificate.ReplayGluing\
    Rows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove576;v19138/EN.Certificate.Repl\
    ayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove214 v19193/EN.Certific\
    ate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v19290/EN.\
    Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v1\
    9332/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve274 v20484/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove296 v20532/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove320 v20717/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove361 v20754/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove410 v27963/EN.Certificate.ReplayGluingRows.Block075.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove437 v28024/EN.Certificate.ReplayGluingRows.Block075.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove454 v28029/EN.Certificate.ReplayGluingRows.B\
    lock075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove471 v28072/EN.Certificate.ReplayGlui\
    ngRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove486 v30018/EN.Certificate.Re\
    playGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove500 v30061/EN.Certif\
    icate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove514 v30138/E\
    N.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove544 \
    v30229/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move576;v19131/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove214 v19186/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove235 v19287/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove253 v19329/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove274 v20469/EN.Certificate.ReplayGluingRows.Block075.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove296 v20517/EN.Certificate.ReplayGluingRows.Block07\
    5.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove320 v20713/EN.Certificate.ReplayGluingRows\
    .Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove361 v20750/EN.Certificate.ReplayGl\
    uingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove410 v27960/EN.Certificate.\
    ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove437 v28020/EN.Cert\
    ificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove454 v28027\
    /EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove47\
    1 v28069/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove486 v30013/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove500 v30056/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove514 v30129/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove544 v30220/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove576;v19135/EN.Certificate.ReplayGluingRows.Block075.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove214 v19190/EN.Certificate.ReplayGluingRows.Block\
    075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v19288/EN.Certificate.ReplayGluingRo\
    ws.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v19330/EN.Certificate.Replay\
    GluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v20476/EN.Certificat\
    e.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove296 v20524/EN.Ce\
    rtificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove320 v207\
    14/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    362 v20751/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove411 v27955/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove437 v28015/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove454 v28015/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove471 v28064/EN.Certificate.ReplayGluingRows.Block075.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove486 v29997/EN.Certificate.ReplayGluingRows.Block075.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove500 v30040/EN.Certificate.ReplayGluingRows.Blo\
    ck075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove514 v30123/EN.Certificate.ReplayGluing\
    Rows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove544 v30214/EN.Certificate.Repl\
    ayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove576"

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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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

end EN.Certificate.ReplayGluingRows.Block075.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block075.Rows016From000

open EN.Certificate.ReplayGluingRows.Block075
    EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 022 starting at column 000. -/
noncomputable def Row022From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;v03162 v03408;v06687 v06887 v08089 v08179;v03195 v03441;v06727 v06927 v0\
    8100 v08190;v03175 v03421;v06694 v06894 v08093 v08183;v06752 v06952 v08100 v08190;v10363 v1064\
    7 v11114 v11339;v10370 v10654 v11114 v11339;v10323 v10591 v11107 v11332;v10291 v10500 v11101 v\
    11326;v10324 v10549 v11101 v11326"

/-- The serialization and relabeling witnesses for row 022 from column 000. -/
noncomputable def Row022From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;v03162/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove17 v03408/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove33;v06687/EN.Certificate.ReplayGluingRows.Block075.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove72 v06887/EN.Certificate.ReplayGluingRows.Block075.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove93 v08089/EN.Certificate.ReplayGluingRows.Block\
    075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove134 v08179/EN.Certificate.ReplayGluingRo\
    ws.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove175;v03195/EN.Certificate.Replay\
    GluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove17 v03441/EN.Certificate\
    .ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove33;v06727/EN.Cert\
    ificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove72 v06927/\
    EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove93 \
    v08100/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move133 v08190/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove174;v03175/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove17 v03421/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove33;v06694/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove73 v06894/EN.Certificate.ReplayGluingRows.Block075.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove94 v08093/EN.Certificate.ReplayGluingRows.Block075.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove138 v08183/EN.Certificate.ReplayGluingRows.Blo\
    ck075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove179;v06752/EN.Certificate.ReplayGluing\
    Rows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove72 v06952/EN.Certificate.Repla\
    yGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove93 v08100/EN.Certificat\
    e.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove135 v08190/EN.Ce\
    rtificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove176;v103\
    63/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    78 v10647/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove96 v11114/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove148 v11339/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove185;v10370/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove78 v10654/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove96 v11114/EN.Certificate.ReplayGluingRows.Block075.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove149 v11339/EN.Certificate.ReplayGluingRows.Block07\
    5.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove186;v10323/EN.Certificate.ReplayGluingRows\
    .Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove78 v10591/EN.Certificate.ReplayGlu\
    ingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove96 v11107/EN.Certificate.Re\
    playGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove148 v11332/EN.Certif\
    icate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove185;v10291/E\
    N.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove78 v\
    10500/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove96 v11101/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove148 v11326/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove185;v10324/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove79 v10549/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove96 v11101/EN.Certificate.ReplayGluingRows.Block075.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove149 v11326/EN.Certificate.ReplayGluingRows.Block075.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove186"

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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
    ";;;;;;;;;;;;;;;;;;;;;;;v17240 v17263 v17395 v17429 v17395 v17429 v17626 v17643 v25433 v25462 v\
    25494 v25552 v25494 v25552 v25590 v25609;v06701 v06901 v08099 v08189;v17242 v17265 v17397 v174\
    31 v17402 v17436 v17628 v17645 v25435 v25464 v25496 v25554 v25508 v25566 v25593 v25612;v06694 \
    v06894 v08093 v08183;v17241 v17264 v17396 v17430 v17396 v17430 v17627 v17644 v25434 v25463 v25\
    495 v25553 v25495 v25553 v25592 v25611;v17243 v17266 v17397 v17431 v17407 v17441 v17628 v1764\
    5 v25432 v25461 v25493 v25551 v25502 v25560 v25591 v25610;v19105 v19160 v19265 v19307 v20489 v\
    20537 v20695 v20732 v27943 v27985 v27994 v28052 v29998 v30041 v30089 v30180;v19106 v19161 v192\
    65 v19307 v20490 v20538 v20695 v20732 v27941 v27983 v27990 v28050 v29996 v30039 v30087 v30178;\
    v19104 v19159 v19264 v19306 v20480 v20528 v20694 v20731 v27940 v27982 v27993 v28049 v29995 v30\
    038 v30086 v30177;v19102 v19157 v19263 v19305 v20466 v20514 v20693 v20730 v27939 v27981 v2799\
    2 v28048 v29993 v30036 v30084 v30175;v19103 v19158 v19263 v19305 v20473 v20521 v20693 v20730 v\
    27938 v27980 v27989 v28047 v29992 v30035 v30083 v30174"

/-- The serialization and relabeling witnesses for row 023 from column 000. -/
noncomputable def Row023From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;v17240/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0001.maskMove209 v17263/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove230 v17395/EN.Certificate.ReplayGluingRows.Block075.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove247 v17429/EN.Certificate.ReplayGluingRows.Block075\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v17395/EN.Certificate.ReplayGluingRows.\
    Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v17429/EN.Certificate.ReplayGlu\
    ingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove315 v17626/EN.Certificate.R\
    eplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove344 v17643/EN.Certi\
    ficate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove393 v25433/\
    EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove43\
    1 v25462/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove449 v25494/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove467 v25552/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove483 v25494/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove497 v25552/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove511 v25590/EN.Certificate.ReplayGluingRows.Block075.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove534 v25609/EN.Certificate.ReplayGluingRows.Block\
    075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove566;v06701/EN.Certificate.ReplayGluingRo\
    ws.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove45 v06901/EN.Certificate.ReplayG\
    luingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove52 v08099/EN.Certificate.\
    ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove105 v08189/EN.Cert\
    ificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove195;v17242\
    /EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove20\
    9 v17265/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove230 v17397/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove247 v17431/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove268 v17402/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove291 v17436/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove315 v17628/EN.Certificate.ReplayGluingRows.Block075.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove344 v17645/EN.Certificate.ReplayGluingRows.Block\
    075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove393 v25435/EN.Certificate.ReplayGluingRo\
    ws.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove431 v25464/EN.Certificate.Replay\
    GluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove449 v25496/EN.Certificat\
    e.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove467 v25554/EN.Ce\
    rtificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove483 v255\
    08/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    497 v25566/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove511 v25593/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove534 v25612/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove566;v06694/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove45 v06894/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove52 v08093/EN.Certificate.ReplayGluingRows.Block075.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove105 v08183/EN.Certificate.ReplayGluingRows.Block\
    075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove195;v17241/EN.Certificate.ReplayGluingRo\
    ws.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove209 v17264/EN.Certificate.Replay\
    GluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove230 v17396/EN.Certificat\
    e.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove247 v17430/EN.Ce\
    rtificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v173\
    96/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    293 v17430/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove317 v17627/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove344 v17644/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove393 v25434/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove431 v25463/EN.Certificate.ReplayGluingRows.Block075.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove449 v25495/EN.Certificate.ReplayGluingRows.Block075.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove467 v25553/EN.Certificate.ReplayGluingRows.Blo\
    ck075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove483 v25495/EN.Certificate.ReplayGluing\
    Rows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove498 v25553/EN.Certificate.Repl\
    ayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove512 v25592/EN.Certific\
    ate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove534 v25611/EN.\
    Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove566;v1\
    7243/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve209 v17266/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove230 v17397/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove248 v17431/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove269 v17407/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove291 v17441/EN.Certificate.ReplayGluingRows.Block075.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove315 v17628/EN.Certificate.ReplayGluingRows.Block075.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove347 v17645/EN.Certificate.ReplayGluingRows.B\
    lock075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove396 v25432/EN.Certificate.ReplayGlui\
    ngRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove431 v25461/EN.Certificate.Re\
    playGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove449 v25493/EN.Certif\
    icate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove467 v25551/E\
    N.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove483 \
    v25502/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move497 v25560/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove511 v25591/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove535 v25610/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove567;v19105/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove214 v19160/EN.Certificate.ReplayGluingRows.Block075.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v19265/EN.Certificate.ReplayGluingRows.Block07\
    5.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v19307/EN.Certificate.ReplayGluingRows\
    .Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v20489/EN.Certificate.ReplayGl\
    uingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove296 v20537/EN.Certificate.\
    ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove320 v20695/EN.Cert\
    ificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove361 v20732\
    /EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove41\
    0 v27943/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove437 v27985/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove454 v27994/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove471 v28052/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove486 v29998/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove501 v30041/EN.Certificate.ReplayGluingRows.Block075.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove515 v30089/EN.Certificate.ReplayGluingRows.Block\
    075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove544 v30180/EN.Certificate.ReplayGluingRo\
    ws.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove576;v19106/EN.Certificate.Replay\
    GluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove214 v19161/EN.Certificat\
    e.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v19265/EN.Ce\
    rtificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v193\
    07/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    275 v20490/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove296 v20538/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove320 v20695/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove362 v20732/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove411 v27941/EN.Certificate.ReplayGluingRows.Block075.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove437 v27983/EN.Certificate.ReplayGluingRows.Block075.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove454 v27990/EN.Certificate.ReplayGluingRows.Blo\
    ck075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove471 v28050/EN.Certificate.ReplayGluing\
    Rows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove486 v29996/EN.Certificate.Repl\
    ayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove501 v30039/EN.Certific\
    ate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove515 v30087/EN.\
    Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove544 v3\
    0178/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve576;v19104/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove214 v19159/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove235 v19264/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove253 v19306/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove274 v20480/EN.Certificate.ReplayGluingRows.Block075.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove296 v20528/EN.Certificate.ReplayGluingRows.Block075.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove320 v20694/EN.Certificate.ReplayGluingRows.B\
    lock075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove361 v20731/EN.Certificate.ReplayGlui\
    ngRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove410 v27940/EN.Certificate.Re\
    playGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove437 v27982/EN.Certif\
    icate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove454 v27993/E\
    N.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove471 \
    v28049/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move486 v29995/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove501 v30038/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove515 v30086/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove544 v30177/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove576;v19102/EN.Certificate.ReplayGluingRows.Block075.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove214 v19157/EN.Certificate.ReplayGluingRows.Block07\
    5.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v19263/EN.Certificate.ReplayGluingRows\
    .Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v19305/EN.Certificate.ReplayGl\
    uingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v20466/EN.Certificate.\
    ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove296 v20514/EN.Cert\
    ificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove320 v20693\
    /EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove36\
    1 v20730/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove410 v27939/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove437 v27981/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove454 v27992/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove471 v28048/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove486 v29993/EN.Certificate.ReplayGluingRows.Block075.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove501 v30036/EN.Certificate.ReplayGluingRows.Block\
    075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove515 v30084/EN.Certificate.ReplayGluingRo\
    ws.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove544 v30175/EN.Certificate.Replay\
    GluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove576;v19103/EN.Certificat\
    e.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove214 v19158/EN.Ce\
    rtificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v192\
    63/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    254 v19305/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove275 v20473/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove296 v20521/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove320 v20693/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove362 v20730/EN.Certificate.ReplayGluingRows.Block075.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove411 v27938/EN.Certificate.ReplayGluingRows.Block075.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove437 v27980/EN.Certificate.ReplayGluingRows.Blo\
    ck075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove454 v27989/EN.Certificate.ReplayGluing\
    Rows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove471 v28047/EN.Certificate.Repl\
    ayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove486 v29992/EN.Certific\
    ate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove501 v30035/EN.\
    Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove515 v3\
    0083/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve544 v30174/EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove576"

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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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
      EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block075.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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

end EN.Certificate.ReplayGluingRows.Block075.Rows016From000
end
