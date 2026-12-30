/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.RowLiteral
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block059.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Targets
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000

public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000



public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0000

public import LeanPool.ErdosNesetril.Certificate.ReplayGluingTemplateBridge
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P055

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block088.Rows008From000

open EN.Certificate.ReplayGluingRows.Block088
    EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 012 starting at column 000. -/
noncomputable def Row012From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;v16039 v16474 v16943 v18530 v16943 v18530 v24232 v26451 v17289 v24283 v19531 v2674\
    8 v19531 v26748 v26999 v36805;v04254 v05873 v06317 v08800;v16041 v16476 v16957 v18539 v16946 v\
    18533 v24223 v26440 v17285 v24277 v19525 v26741 v19523 v26738 v26994 v36792;v04243 v05855 v062\
    40 v08709;v16040 v16475 v16956 v18538 v16944 v18531 v24218 v26434 v17280 v24271 v19518 v26733 \
    v19508 v26721 v26987 v36785;v04227 v05839 v06346 v08837;v16044 v16480 v16964 v18548 v16570 v17\
    812 v22221 v22805 v17129 v22348 v19134 v26202 v18728 v22997 v26305 v30581;v04254 v05873 v0631\
    8 v08802;v16041 v16476 v16957 v18539 v16566 v17807 v22209 v22787 v17125 v22342 v19124 v26190 v\
    18724 v22984 v26299 v30554;v04244 v05856 v06241 v08711;v16037 v16471 v16952 v18526 v16554 v177\
    93 v22196 v22772 v17120 v22330 v19118 v26183 v18712 v22960 v26294 v30537;v16041 v16476 v16946 \
    v18533 v16566 v17807 v22203 v22780 v17114 v22337 v19103 v26175 v18718 v22977 v26286 v30546;v16\
    091 v17239 v17246 v19344 v17342 v19641 v24350 v26880 v17346 v24355 v19651 v26891 v19748 v2709\
    1 v27098 v36891;v16096 v17251 v17251 v19351 v17338 v19635 v24345 v26873 v17338 v24345 v19635 v\
    26873 v19743 v27084 v27084 v36885;v16094 v17243 v17248 v19347 v17325 v19611 v24330 v26846 v173\
    32 v24339 v19628 v26865 v19730 v27057 v27067 v36870;v05427 v08245 v09526 v09839;v16335 v17681 \
    v18226 v19064 v18218 v19055 v27422 v27729 v24545 v32062 v27528 v32260 v27511 v32216 v38263 v38\
    502;v16340 v17687 v18232 v19071 v18232 v19071 v27429 v27737 v24544 v32079 v27512 v32256 v2751\
    2 v32256 v38284 v38529;v05458 v08295 v09592 v10028;v16341 v17690 v18240 v19082 v18235 v19076 v\
    27434 v27743 v24546 v32076 v27529 v32252 v27514 v32251 v38281 v38526;v05465 v08290 v09558 v099\
    30;v16342 v17689 v18241 v19081 v18233 v19073 v27432 v27741 v24547 v32073 v27530 v32247 v27518 \
    v32240 v38278 v38523"

/-- Consecutive entries of Row012From000Witnesses, part 0. -/
noncomputable def Row012From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;v16039/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMov\
    es.P\
    art0001.maskMove189 v16474/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove220 v16943/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove248 v18530/EN.Certificate.ReplayGluingRows.Block088.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove262 v16943/EN.Certificate.ReplayGluingRows.Block088.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v18530/EN.Certificate.ReplayGluingRows.Blo\
    ck088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove289 v24232/EN.Certificate.ReplayGluing\
    Rows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove303 v26451/EN.Certificate.Repl\
    ayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove322 v17289/EN.Certific\
    ate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v24283/EN.\
    Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove363 v1\
    9531/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve386 v26748/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove396 v19531/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove408 v26748/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove420 v26999/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove431 v36805/EN.Certificate.ReplayGluingRows.Block088.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove449;v04254/EN.Certificate.ReplayGluingRows.Block088.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove61 v05873/EN.Certificate.ReplayGluingRows.Bl\
    ock088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove122 v06317/EN.Certificate.ReplayGluin\
    gRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove172 v08800/EN.Certificate.Rep\
    layGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove182;v16041/EN.Certifi\
    cate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove189 v16476/EN\
    .Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove220 v\
    16957/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
    ove248 v18539/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    02.maskMove262 v16946/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0002.maskMove275 v18533/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0002.maskMove289 v24223/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0002.maskMove302 v26440/EN.Certificate.ReplayGluingRows.Block088.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0002.maskMove321 v17285/EN.Certificate.ReplayGluingRows.Block088\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v24277/EN.Certificate.ReplayGluingRows.\
    Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove363 v19525/EN.Certificate.ReplayGlu\
    ingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove386 v26741/EN.Certificate.R\
    eplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove396 v19523/EN.Certi\
    ficate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove408 v26738/\
    EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove42\
    0 v26994/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove431 v36792/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove448;v04243/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove62 v05855/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove123 v06240/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove172 v08709/EN.Certificate.ReplayGluingRows.Block088.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove182;v16040/EN.Certificate.ReplayGluingRows.Block0\
    88.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove191 v16475/EN.Certificate.ReplayGluingRow\
    s.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove222 v16956/EN.Certificate.ReplayG\
    luingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v18538/EN.Certificate\
    .ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v16944/EN.Cer\
    tificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v1853\
    1/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove2\
    89 v24218/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.m\
    askMove303 v26434/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0002.maskMove322 v17280/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0002.maskMove339 v24271/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0002.maskMove365 v19518/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0003.maskMove386 v26733/EN.Certificate.ReplayGluingRows.Block088.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0003.maskMove396 v19508/EN.Certificate.ReplayGluingRows.Bloc\
    k088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove408 v26721/EN.Certificate.ReplayGluingR\
    ows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove420 v26987/EN.Certificate.Repla\
    yGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove432 v36785/EN.Certifica\
    te.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove449;v04227/EN.C\
    ertificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove60 v058\
    39/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    121 v06346/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove172 v08837/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove182;v16044/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove193 v16480/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove224 v16964/EN.Certificate.ReplayGluingRows.Block088.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove249 v18548/EN.Certificate.ReplayGluingRows.Block088.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove263 v16570/EN.Certificate.ReplayGluingRows.Blo\
    ck088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove276 v17812/EN.Certificate.ReplayGluing\
    Rows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove290 v22221/EN.Certificate.Repl\
    ayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove304 v22805/EN.Certific\
    ate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove323 v17129/EN.\
    Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove341 v2\
    2348/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve367 v19134/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove387 v26202/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove397 v18728/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove409 v22997/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove421 v26305/EN.Certificate.ReplayGluingRows.Block088.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove433 v30581/EN.Certificate.ReplayGluingRows.Block088.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove450;v04254/EN.Certificate.ReplayGluingRows.B\
    lock088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove59 v05873/EN.Certificate.ReplayGluin\
    gRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove120 v06318/EN.Certificate.Rep\
    layGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove172 v08802/EN.Certifi\
    cate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove182;v16041/EN\
    .Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove192 v\
    16476/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
    ove223 v16957/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove249 v18539/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0002.maskMove263 v16566/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0002.maskMove276 v17807/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0002.maskMove290 v22209/EN.Certificate.ReplayGluingRows.Block088.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0002.maskMove304 v22787/EN.Certificate.ReplayGluingRows.Block088\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove323 v17125/EN.Certificate.ReplayGluingRows.\
    Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v22342/EN.Certificate.ReplayGlu\
    ingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove366 v19124/EN.Certificate.R\
    eplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove387 v26190/EN.Certi\
    ficate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove397 v18724/\
    EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove40\
    9 v22984/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove421 v26299/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove433 v30554/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove450;v04244/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove62 v05856/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove123 v06241/EN.Certificate.ReplayGluingRows.Block088.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove172 v08711/EN.Certificate.ReplayGluingRows.Block0\
    88.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove182;v16037/EN.Certificate.ReplayGluingRow\
    s.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove193 v16471/EN.Certificate.ReplayG\
    luingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove224 v16952/EN.Certificate\
    .ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove249 v18526/EN.Cer\
    tificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove263 v1655\
    4/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove2\
    76 v17793/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.m\
    askMove290 v22196/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0002.maskMove304 v22772/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0002.maskMove323 v17120/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0002.maskMove341 v22330/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0002.maskMove367 v19118/EN.Certificate.ReplayGluingRows.Block088.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0003.maskMove387 v26183/EN.Certificate.ReplayGluingRows.Bloc\
    k088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove397 v18712/EN.Certificate.ReplayGluingR\
    ows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove409 v22960/EN.Certificate.Repla\
    yGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove421 v26294/EN.Certifica\
    te.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove433 v30537/EN.C\
    ertificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove450;v16\
    041/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMov\
    e194 v16476/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001\
    .maskMove225 v16946/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove249 v18533/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0002.maskMove263 v16566/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0002.maskMove277 v17807/EN.Certificate.ReplayGluingRows.Block088.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0002.maskMove291 v22203/EN.Certificate.ReplayGluingRows.Block088.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove304 v22780/EN.Certificate.ReplayGluingRows.Bl\
    ock088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove323 v17114/EN.Certificate.ReplayGluin\
    gRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v22337/EN.Certificate.Rep\
    layGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove366 v19103/EN.Certifi\
    cate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove387 v26175/EN\
    .Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove397 v\
    18718/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskM\
    ove409 v22977/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    03.maskMove421 v26286/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0003.maskMove433 v30546/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0003.maskMove450;v16091/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove196 v17239/EN.Certificate.ReplayGluingRows.Block088.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove227 v17246/EN.Certificate.ReplayGluingRows.Block088\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove250 v19344/EN.Certificate.ReplayGluingRows.\
    Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove264 v17342/EN.Certificate.ReplayGlu\
    ingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 v19641/EN.Certificate.R\
    eplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove292 v24350/EN.Certi\
    ficate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove305 v26880/\
    EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove32\
    4 v17346/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove343 v24355/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove369 v19651/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove388 v26891/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove398 v19748/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove411 v27091/EN.Certificate.ReplayGluingRows.Block088.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove422 v27098/EN.Certificate.ReplayGluingRows.Block\
    088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove435 v36891/EN.Certificate.ReplayGluingRo\
    ws.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove451;v16096/EN.Certificate.Replay\
    GluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove197 v17251/EN.Certificat\
    e.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove228 v17251/EN.Ce\
    rtificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v193\
    51/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    265 v17338/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove278 v19635/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove292 v24345/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove305 v26873/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove324 v17338/EN.Certificate.ReplayGluingRows.Block088.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove342 v24345/EN.Certificate.ReplayGluingRows.Block088.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove368 v19635/EN.Certificate.ReplayGluingRows.Blo\
    ck088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove388 v26873/EN.Certificate.ReplayGluing\
    Rows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove398 v19743/EN.Certificate.Repl\
    ayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove411 v27084/EN.Certific\
    ate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove422 v27084/EN.\
    Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove435 v3\
    6885/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve451"

/-- Consecutive entries of Row012From000Witnesses, part 1. -/
noncomputable def Row012From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v16094/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove198 v17243/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove229 v17248/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove251 v19347/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove265 v17325/EN.Certificate.ReplayGluingRows.Block088.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove278 v19611/EN.Certificate.ReplayGluingRows.Block088.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove292 v24330/EN.Certificate.ReplayGluingRows.B\
    lock088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove305 v26846/EN.Certificate.ReplayGlui\
    ngRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove324 v17332/EN.Certificate.Re\
    playGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove343 v24339/EN.Certif\
    icate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove369 v19628/E\
    N.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove388 \
    v26865/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move398 v19730/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove411 v27057/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove422 v27067/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove435 v36870/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove451;v05427/EN.Certificate.ReplayGluingRows.Block088.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove86 v08245/EN.Certificate.ReplayGluingRows.Block088\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove148 v09526/EN.Certificate.ReplayGluingRows.\
    Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove174 v09839/EN.Certificate.ReplayGlu\
    ingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove184;v16335/EN.Certificate.R\
    eplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove210 v17681/EN.Certi\
    ficate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove240 v18226/\
    EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove25\
    8 v19064/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove271 v18218/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove284 v19055/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove297 v27422/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove312 v27729/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove330 v24545/EN.Certificate.ReplayGluingRows.Block088.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove351 v32062/EN.Certificate.ReplayGluingRows.Block\
    088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove378 v27528/EN.Certificate.ReplayGluingRo\
    ws.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove392 v32260/EN.Certificate.Replay\
    GluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove403 v27511/EN.Certificat\
    e.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove415 v32216/EN.Ce\
    rtificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove427 v382\
    63/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    441 v38502/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove457;v16340/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove210 v17687/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove241 v18232/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove258 v19071/EN.Certificate.ReplayGluingRows.Block088.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove271 v18232/EN.Certificate.ReplayGluingRows.Block088.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove284 v19071/EN.Certificate.ReplayGluingRows.Blo\
    ck088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove297 v27429/EN.Certificate.ReplayGluing\
    Rows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove312 v27737/EN.Certificate.Repl\
    ayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove330 v24544/EN.Certific\
    ate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove351 v32079/EN.\
    Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove379 v2\
    7512/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve392 v32256/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove403 v27512/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove415 v32256/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove427 v38284/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove441 v38529/EN.Certificate.ReplayGluingRows.Block088.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove457;v05458/EN.Certificate.ReplayGluingRows.Block088.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove86 v08295/EN.Certificate.ReplayGluingRows.Bl\
    ock088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove149 v09592/EN.Certificate.ReplayGluin\
    gRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove174 v10028/EN.Certificate.Rep\
    layGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove184;v16341/EN.Certifi\
    cate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove210 v17690/EN\
    .Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v\
    18240/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskM\
    ove258 v19082/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    02.maskMove271 v18235/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0002.maskMove284 v19076/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0002.maskMove297 v27434/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0002.maskMove313 v27743/EN.Certificate.ReplayGluingRows.Block088.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0002.maskMove331 v24546/EN.Certificate.ReplayGluingRows.Block088\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove351 v32076/EN.Certificate.ReplayGluingRows.\
    Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove379 v27529/EN.Certificate.ReplayGlu\
    ingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove392 v32252/EN.Certificate.R\
    eplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove403 v27514/EN.Certi\
    ficate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove415 v32251/\
    EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove42\
    7 v38281/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove442 v38526/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove458;v05465/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove87 v08290/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove148 v09558/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove175 v09930/EN.Certificate.ReplayGluingRows.Block088.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove184;v16342/EN.Certificate.ReplayGluingRows.Block0\
    88.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove212 v17689/EN.Certificate.ReplayGluingRow\
    s.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove240 v18241/EN.Certificate.ReplayG\
    luingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove258 v19081/EN.Certificate\
    .ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove271 v18233/EN.Cer\
    tificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove284 v1907\
    3/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove2\
    97 v27432/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.m\
    askMove313 v27741/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0002.maskMove331 v24547/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0002.maskMove353 v32073/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0002.maskMove378 v27530/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0003.maskMove392 v32247/EN.Certificate.ReplayGluingRows.Block088.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0003.maskMove403 v27518/EN.Certificate.ReplayGluingRows.Bloc\
    k088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove415 v32240/EN.Certificate.ReplayGluingR\
    ows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove427 v38278/EN.Certificate.Repla\
    yGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove441 v38523/EN.Certifica\
    te.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove457"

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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
    ";;;;;;;;;;;;;v01382 v02154;v04249 v05868 v06303 v08765;v01323 v02070;v04227 v05839 v0626\
      8 v08723;v01407 v02198;v04114 v04616 v05641 v06581;v01386 v02162;v04102 v04599 v05620 v0\
      6553;v01328 v02082;v04084 v04574 v05557 v06476;v04107 v04604 v05592 v06518;v04358 v0675\
      2 v06758 v09295;v04352 v06745 v06745 v09275;v04334 v06680 v06720 v09234;v02550 v02753;v0\
      5434 v08273 v09566 v10007;v05458 v08295 v09592 v10028;v02524 v02774;v05470 v08336 v0960\
      6 v10049;v02533 v02698;v05477 v08331 v09611 v10042"

/-- The serialization and relabeling witnesses for row 013 from column 000. -/
noncomputable def Row013From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;v01382/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove0 v02154/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove35;v04249/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove57 v05868/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove97 v06303/EN.Certificate.ReplayGluingRows.Block088.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove119 v08765/EN.Certificate.ReplayGluingRows.Block08\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove156;v01323/EN.Certificate.ReplayGluingRows\
    .Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove1 v02070/EN.Certificate.ReplayGlui\
    ngRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove36;v04227/EN.Certificate.Rep\
    layGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove58 v05839/EN.Certific\
    ate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove98 v06268/EN.C\
    ertificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove119 v08\
    723/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMov\
    e156;v01407/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove1 v02198/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove36;v04114/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove64 v04616/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove100 v05641/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove124 v06581/EN.Certificate.ReplayGluingRows.Block088.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove157;v01386/EN.Certificate.ReplayGluingRows.Block0\
    88.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove0 v02162/EN.Certificate.ReplayGluingRows.\
    Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove35;v04102/EN.Certificate.ReplayGlui\
    ngRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove63 v04599/EN.Certificate.Rep\
    layGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove99 v05620/EN.Certific\
    ate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove124 v06553/EN.\
    Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove157;v0\
    1328/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve1 v02082/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove36;v04084/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove64 v04574/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove100 v05557/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove124 v06476/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove157;v04107/EN.Certificate.ReplayGluingRows.Block088.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove63 v04604/EN.Certificate.ReplayGluingRows.Block0\
    88.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove99 v05592/EN.Certificate.ReplayGluingRows\
    .Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove124 v06518/EN.Certificate.ReplayGl\
    uingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove157;v04358/EN.Certificate.\
    ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove69 v06752/EN.Certi\
    ficate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove103 v06758/\
    EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove12\
    7 v09295/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove158;v04352/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove68 v06745/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove102 v06745/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove127 v09275/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove158;v04334/EN.Certificate.ReplayGluingRows.Block088.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove69 v06680/EN.Certificate.ReplayGluingRows.Block08\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove103 v06720/EN.Certificate.ReplayGluingRows\
    .Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove127 v09234/EN.Certificate.ReplayGl\
    uingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove158;v02550/EN.Certificate.\
    ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove16 v02753/EN.Certi\
    ficate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove41;v05434/E\
    N.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove79 v\
    08273/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove112 v09566/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove143 v10007/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0001.maskMove168;v05458/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove80 v08295/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove113 v09592/EN.Certificate.ReplayGluingRows.Block088.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove143 v10028/EN.Certificate.ReplayGluingRows.Block088.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove168;v02524/EN.Certificate.ReplayGluingRows.B\
    lock088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove17 v02774/EN.Certificate.ReplayGluin\
    gRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove42;v05470/EN.Certificate.Repl\
    ayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove80 v08336/EN.Certifica\
    te.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove113 v09606/EN.C\
    ertificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove143 v10\
    049/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMov\
    e168;v02533/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove19 v02698/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove41;v05477/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove80 v08331/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove112 v09611/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove144 v10042/EN.Certificate.ReplayGluingRows.Block088.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove168"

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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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

end EN.Certificate.ReplayGluingRows.Block088.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block088.Rows008From000

open EN.Certificate.ReplayGluingRows.Block088
    EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 014 starting at column 000. -/
noncomputable def Row014From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;v16045 v16482 v16966 v18551 v16966 v18551 v24221 v26438 v17284 v24276 v19522 v26\
    737 v19522 v26737 v26993 v36790;v04227 v05839 v06226 v08674;v16044 v16480 v16964 v18548 v1696\
    1 v18544 v24214 v26430 v17279 v24270 v19515 v26729 v19507 v26720 v26985 v36781;v04243 v05855 v\
    06311 v08774;v16040 v16475 v16956 v18538 v16565 v17803 v22208 v22785 v17126 v22344 v19125 v261\
    91 v18725 v22986 v26301 v30556;v04250 v05869 v06304 v08767;v16038 v16473 v16954 v18536 v16563 \
    v17801 v22205 v22781 v17124 v22341 v19122 v26188 v18723 v22982 v26298 v30549;v04228 v05840 v06\
    227 v08676;v16034 v16468 v16949 v18523 v16552 v17788 v22192 v22766 v17119 v22329 v19116 v2618\
    1 v18711 v22958 v26293 v30532;v16039 v16474 v16943 v18530 v16564 v17802 v22199 v22774 v17113 v\
    22336 v19101 v26173 v18717 v22975 v26285 v30541;v16094 v17243 v17248 v19347 v17337 v19633 v243\
    43 v26870 v17339 v24344 v19636 v26872 v19744 v27083 v27085 v36883;v16095 v17250 v17250 v19350 \
    v17336 v19632 v24342 v26869 v17336 v24342 v19632 v26869 v19742 v27082 v27082 v36882;v16091 v17\
    239 v17246 v19344 v17323 v19608 v24327 v26842 v17330 v24335 v19625 v26861 v19729 v27055 v2706\
    5 v36866;v05434 v08273 v09533 v09853;v16336 v17685 v18229 v19069 v18222 v19061 v27427 v27735 v\
    24551 v32061 v27535 v32253 v27522 v32215 v38260 v38499;v16341 v17690 v18235 v19076 v18240 v190\
    82 v27434 v27743 v24546 v32076 v27514 v32251 v27529 v32252 v38281 v38526;v05470 v08336 v09606 \
    v10049;v16343 v17697 v18249 v19097 v18249 v19097 v27443 v27756 v24555 v32075 v27540 v32250 v27\
    540 v32250 v38280 v38525;v05477 v08331 v09572 v09944;v16344 v17696 v18250 v19096 v18244 v1909\
    1 v27439 v27752 v24556 v32072 v27541 v32245 v27544 v32239 v38276 v38521"

/-- Consecutive entries of Row014From000Witnesses, part 0. -/
noncomputable def Row014From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;v16045/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskM\
    oves\
    .Part0001.maskMove189 v16482/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove220 v16966/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove248 v18551/EN.Certificate.ReplayGluingRows.Block088.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v16966/EN.Certificate.ReplayGluingRows.Block088.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v18551/EN.Certificate.ReplayGluingRows.B\
    lock088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove289 v24221/EN.Certificate.ReplayGlui\
    ngRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove303 v26438/EN.Certificate.Re\
    playGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove322 v17284/EN.Certif\
    icate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v24276/E\
    N.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove363 \
    v19522/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move386 v26737/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove396 v19522/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove408 v26737/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove420 v26993/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove431 v36790/EN.Certificate.ReplayGluingRows.Block088.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove449;v04227/EN.Certificate.ReplayGluingRows.Block08\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove62 v05839/EN.Certificate.ReplayGluingRows.\
    Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove123 v06226/EN.Certificate.ReplayGlu\
    ingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove172 v08674/EN.Certificate.R\
    eplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove182;v16044/EN.Certi\
    ficate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove191 v16480/\
    EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove22\
    2 v16964/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove248 v18548/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove262 v16961/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove275 v18544/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove289 v24214/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove303 v26430/EN.Certificate.ReplayGluingRows.Block088.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove322 v17279/EN.Certificate.ReplayGluingRows.Block\
    088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove339 v24270/EN.Certificate.ReplayGluingRo\
    ws.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove365 v19515/EN.Certificate.Replay\
    GluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove386 v26729/EN.Certificat\
    e.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove396 v19507/EN.Ce\
    rtificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove408 v267\
    20/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    420 v26985/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove432 v36781/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove449;v04243/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove60 v05855/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove121 v06311/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0001.maskMove172 v08774/EN.Certificate.ReplayGluingRows.Block088.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove182;v16040/EN.Certificate.ReplayGluingRows.Bloc\
    k088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove193 v16475/EN.Certificate.ReplayGluingR\
    ows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove224 v16956/EN.Certificate.Repla\
    yGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove249 v18538/EN.Certifica\
    te.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove263 v16565/EN.C\
    ertificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove276 v17\
    803/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMov\
    e290 v22208/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002\
    .maskMove304 v22785/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0002.maskMove323 v17126/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0002.maskMove341 v22344/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0002.maskMove367 v19125/EN.Certificate.ReplayGluingRows.Block088.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0003.maskMove387 v26191/EN.Certificate.ReplayGluingRows.Block088.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove397 v18725/EN.Certificate.ReplayGluingRows.Bl\
    ock088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove409 v22986/EN.Certificate.ReplayGluin\
    gRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove421 v26301/EN.Certificate.Rep\
    layGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove433 v30556/EN.Certifi\
    cate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove450;v04250/EN\
    .Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove61 v0\
    5869/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve122 v06304/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove172 v08767/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove182;v16038/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove192 v16473/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove223 v16954/EN.Certificate.ReplayGluingRows.Block088.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove249 v18536/EN.Certificate.ReplayGluingRows.Block088.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove263 v16563/EN.Certificate.ReplayGluingRows.B\
    lock088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove276 v17801/EN.Certificate.ReplayGlui\
    ngRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove290 v22205/EN.Certificate.Re\
    playGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove304 v22781/EN.Certif\
    icate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove323 v17124/E\
    N.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 \
    v22341/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move366 v19122/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove387 v26188/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove397 v18723/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove409 v22982/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove421 v26298/EN.Certificate.ReplayGluingRows.Block088.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove433 v30549/EN.Certificate.ReplayGluingRows.Block08\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove450;v04228/EN.Certificate.ReplayGluingRows\
    .Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove62 v05840/EN.Certificate.ReplayGlu\
    ingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove123 v06227/EN.Certificate.R\
    eplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove172 v08676/EN.Certi\
    ficate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove182;v16034/\
    EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove19\
    3 v16468/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove224 v16949/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove249 v18523/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove263 v16552/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove276 v17788/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove290 v22192/EN.Certificate.ReplayGluingRows.Block088.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove304 v22766/EN.Certificate.ReplayGluingRows.Block\
    088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove323 v17119/EN.Certificate.ReplayGluingRo\
    ws.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove341 v22329/EN.Certificate.Replay\
    GluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove367 v19116/EN.Certificat\
    e.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove387 v26181/EN.Ce\
    rtificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove397 v187\
    11/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    409 v22958/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove421 v26293/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove433 v30532/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove450;v16039/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove192 v16474/EN.Certificate.ReplayGluingRows.Block088.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove223 v16943/EN.Certificate.ReplayGluingRows.Block088.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove249 v18530/EN.Certificate.ReplayGluingRows.Blo\
    ck088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove263 v16564/EN.Certificate.ReplayGluing\
    Rows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove276 v17802/EN.Certificate.Repl\
    ayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove290 v22199/EN.Certific\
    ate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove304 v22774/EN.\
    Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove323 v1\
    7113/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve340 v22336/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove366 v19101/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove387 v26173/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove397 v18717/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove409 v22975/EN.Certificate.ReplayGluingRows.Block088.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove421 v26285/EN.Certificate.ReplayGluingRows.Block088.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove433 v30541/EN.Certificate.ReplayGluingRows.B\
    lock088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove450;v16094/EN.Certificate.ReplayGlui\
    ngRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove196 v17243/EN.Certificate.Re\
    playGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove227 v17248/EN.Certif\
    icate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove250 v19347/E\
    N.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove264 \
    v17337/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move278 v19633/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove292 v24343/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove305 v26870/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove324 v17339/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove343 v24344/EN.Certificate.ReplayGluingRows.Block088.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove369 v19636/EN.Certificate.ReplayGluingRows.Block08\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove388 v26872/EN.Certificate.ReplayGluingRows\
    .Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove398 v19744/EN.Certificate.ReplayGl\
    uingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove411 v27083/EN.Certificate.\
    ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove422 v27085/EN.Cert\
    ificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove435 v36883\
    /EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove45\
    1;v16095/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove197 v17250/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove228 v17250/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove251 v19350/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove265 v17336/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove278 v19632/EN.Certificate.ReplayGluingRows.Block088.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove292 v24342/EN.Certificate.ReplayGluingRows.Block\
    088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove305 v26869/EN.Certificate.ReplayGluingRo\
    ws.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove324 v17336/EN.Certificate.Replay\
    GluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove342 v24342/EN.Certificat\
    e.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove368 v19632/EN.Ce\
    rtificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove388 v268\
    69/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    398 v19742/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove411 v27082/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove422 v27082/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove435 v36882/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove451;v16091/EN.Certificate.ReplayGluingRows.Block088.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove198 v17239/EN.Certificate.ReplayGluingRows.Block088.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v17246/EN.Certificate.ReplayGluingRows.Blo\
    ck088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v19344/EN.Certificate.ReplayGluing\
    Rows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove265 v17323/EN.Certificate.Repl\
    ayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 v19608/EN.Certific\
    ate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove292 v24327/EN.\
    Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove305 v2\
    6842/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve324 v17330/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove343 v24335/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove369 v19625/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove388 v26861/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove398 v19729/EN.Certificate.ReplayGluingRows.Block088.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove411 v27055/EN.Certificate.ReplayGluingRows.Block088.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove422 v27065/EN.Certificate.ReplayGluingRows.B\
    lock088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove435 v36866/EN.Certificate.ReplayGlui\
    ngRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove451;v05434/EN.Certificate.Re\
    playGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove86 v08273/EN.Certifi\
    cate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove148 v09533/EN\
    .Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove174 v\
    09853/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
    ove184"

/-- Consecutive entries of Row014From000Witnesses, part 1. -/
noncomputable def Row014From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v16336/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove210 v17685/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0001.maskMove240 v18229/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0002.maskMove258 v19069/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0002.maskMove271 v18222/EN.Certificate.ReplayGluingRows.Block088.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0002.maskMove284 v19061/EN.Certificate.ReplayGluingRows.Block088\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove297 v27427/EN.Certificate.ReplayGluingRows.\
    Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove312 v27735/EN.Certificate.ReplayGlu\
    ingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove330 v24551/EN.Certificate.R\
    eplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove351 v32061/EN.Certi\
    ficate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove378 v27535/\
    EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove39\
    2 v32253/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove403 v27522/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove415 v32215/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove427 v38260/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove441 v38499/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove457;v16341/EN.Certificate.ReplayGluingRows.Block088.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove211 v17690/EN.Certificate.ReplayGluingRows.Block\
    088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v18235/EN.Certificate.ReplayGluingRo\
    ws.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove258 v19076/EN.Certificate.Replay\
    GluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove271 v18240/EN.Certificat\
    e.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove284 v19082/EN.Ce\
    rtificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove297 v274\
    34/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    312 v27743/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove330 v24546/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove352 v32076/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove380 v27514/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove392 v32251/EN.Certificate.ReplayGluingRows.Block088.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove403 v27529/EN.Certificate.ReplayGluingRows.Block088.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove415 v32252/EN.Certificate.ReplayGluingRows.Blo\
    ck088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove427 v38281/EN.Certificate.ReplayGluing\
    Rows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove441 v38526/EN.Certificate.Repl\
    ayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove457;v05470/EN.Certific\
    ate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove86 v08336/EN.C\
    ertificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove149 v09\
    606/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMov\
    e174 v10049/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001\
    .maskMove184;v16343/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove210 v17697/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove241 v18249/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0002.maskMove258 v19097/EN.Certificate.ReplayGluingRows.Block088.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0002.maskMove271 v18249/EN.Certificate.ReplayGluingRows.Block088.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove284 v19097/EN.Certificate.ReplayGluingRows.Bl\
    ock088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove297 v27443/EN.Certificate.ReplayGluin\
    gRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove312 v27756/EN.Certificate.Rep\
    layGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove330 v24555/EN.Certifi\
    cate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove351 v32075/EN\
    .Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove379 v\
    27540/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskM\
    ove392 v32250/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    03.maskMove403 v27540/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0003.maskMove415 v32250/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0003.maskMove427 v38280/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0003.maskMove441 v38525/EN.Certificate.ReplayGluingRows.Block088.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0003.maskMove457;v05477/EN.Certificate.ReplayGluingRows.Block088\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove87 v08331/EN.Certificate.ReplayGluingRows.B\
    lock088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove148 v09572/EN.Certificate.ReplayGlui\
    ngRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove175 v09944/EN.Certificate.Re\
    playGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove184;v16344/EN.Certif\
    icate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove212 v17696/E\
    N.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove240 \
    v18250/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move258 v19096/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove271 v18244/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove284 v19091/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove297 v27439/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove312 v27752/EN.Certificate.ReplayGluingRows.Block088.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove330 v24556/EN.Certificate.ReplayGluingRows.Block08\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove353 v32072/EN.Certificate.ReplayGluingRows\
    .Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove378 v27541/EN.Certificate.ReplayGl\
    uingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove392 v32245/EN.Certificate.\
    ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove403 v27544/EN.Cert\
    ificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove415 v32239\
    /EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove42\
    7 v38276/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove441 v38521/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove457"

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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
    ";;;;;;;;;;;;;;;v01303 v02054;v04220 v05832 v06219 v08667;v01370 v02145;v04096 v04592 v05536 v0\
    6455;v01328 v02082;v04084 v04574 v05515 v06427;v01307 v02062;v04077 v04568 v05501 v06413;v0408\
    4 v04574 v05508 v06420;v04347 v06694 v06701 v09214;v04334 v06680 v06680 v09194;v04328 v06666 v\
    06673 v09188;v02544 v02677;v05441 v08266 v09552 v09923;v05465 v08290 v09558 v09930;v02533 v026\
    98;v05477 v08331 v09572 v09944;v02541 v02664;v05489 v08324 v09565 v09937"

/-- The serialization and relabeling witnesses for row 015 from column 000. -/
noncomputable def Row015From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;v01303/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0000.maskMove0 v02054/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove35;v04220/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove57 v05832/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove97 v06219/EN.Certificate.ReplayGluingRows.Block088.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove119 v08667/EN.Certificate.ReplayGluingRows.Block\
    088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove156;v01370/EN.Certificate.ReplayGluingRo\
    ws.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove0 v02145/EN.Certificate.ReplayGl\
    uingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove35;v04096/EN.Certificate.R\
    eplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove63 v04592/EN.Certif\
    icate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove99 v05536/EN\
    .Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove124 v\
    06455/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
    ove157;v01328/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove0 v02082/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove35;v04084/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove63 v04574/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove99 v05515/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove124 v06427/EN.Certificate.ReplayGluingRows.Block088.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove157;v01307/EN.Certificate.ReplayGluingRows.Block\
    088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove0 v02062/EN.Certificate.ReplayGluingRows\
    .Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove35;v04077/EN.Certificate.ReplayGlu\
    ingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove63 v04568/EN.Certificate.Re\
    playGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove99 v05501/EN.Certifi\
    cate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove124 v06413/EN\
    .Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove157;v\
    04084/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove65 v04574/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove101 v05508/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove124 v06420/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove157;v04347/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove68 v06694/EN.Certificate.ReplayGluingRows.Block088.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove102 v06701/EN.Certificate.ReplayGluingRows.Block088.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove127 v09214/EN.Certificate.ReplayGluingRows.Bl\
    ock088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove158;v04334/EN.Certificate.ReplayGluin\
    gRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove68 v06680/EN.Certificate.Repl\
    ayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove102 v06680/EN.Certific\
    ate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove127 v09194/EN.\
    Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove158;v0\
    4328/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve68 v06666/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove102 v06673/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove127 v09188/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove158;v02544/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove20 v02677/EN.Certificate.ReplayGluingRows.Block088.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove42;v05441/EN.Certificate.ReplayGluingRows.Block088.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove79 v08266/EN.Certificate.ReplayGluingRows.Block\
    088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove112 v09552/EN.Certificate.ReplayGluingRo\
    ws.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove144 v09923/EN.Certificate.Replay\
    GluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove168;v05465/EN.Certificat\
    e.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove79 v08290/EN.Cer\
    tificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove113 v0955\
    8/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove1\
    44 v09930/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove168;v02533/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove18 v02698/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove42;v05477/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove79 v08331/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove113 v09572/EN.Certificate.ReplayGluingRows.Block088.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove144 v09944/EN.Certificate.ReplayGluingRows.Block08\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove168;v02541/EN.Certificate.ReplayGluingRows\
    .Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove22 v02664/EN.Certificate.ReplayGlu\
    ingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove42;v05489/EN.Certificate.Re\
    playGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove80 v08324/EN.Certifi\
    cate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove113 v09565/EN\
    .Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove144 v\
    09937/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
    ove168"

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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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

end EN.Certificate.ReplayGluingRows.Block088.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block088.Rows016From000

open EN.Certificate.ReplayGluingRows.Block088
    EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 016 starting at column 000. -/
noncomputable def Row016From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;v16043 v16479 v16960 v18543 v16960 v18543 v24213 v26429 v17278 v24269 v19506 v\
    26719 v19506 v26719 v26984 v36780;v04237 v05849 v06276 v08732;v16036 v16470 v16938 v18517 v165\
    59 v17796 v22187 v22761 v17122 v22333 v19112 v26167 v18721 v22971 v26290 v30529;v04228 v05840 \
    v06269 v08725;v16034 v16468 v16936 v18515 v16558 v17795 v22184 v22757 v17119 v22329 v19109 v26\
    164 v18717 v22967 v26285 v30522;v04221 v05833 v06220 v08669;v16033 v16467 v16935 v18513 v1655\
    1 v17787 v22182 v22755 v17118 v22327 v19108 v26163 v18710 v22956 v26284 v30520;v16034 v16468 v\
    16934 v18514 v16558 v17795 v22183 v22756 v17112 v22328 v19099 v26162 v18716 v22966 v26283 v305\
    21;v16093 v17241 v17242 v19339 v17331 v19618 v24336 v26853 v17334 v24338 v19621 v26855 v19739 \
    v27075 v27077 v36877;v16091 v17239 v17239 v19337 v17330 v19617 v24335 v26852 v17330 v24335 v19\
    617 v26852 v19737 v27074 v27074 v36876;v16090 v17237 v17238 v19336 v17322 v19606 v24326 v2684\
    0 v17329 v24334 v19616 v26851 v19728 v27054 v27064 v36865;v05441 v08266 v09532 v09846;v16337 v\
    17684 v18227 v19066 v18223 v19060 v27425 v27733 v24552 v32060 v27539 v32242 v27523 v32214 v382\
    59 v38498;v16342 v17689 v18233 v19073 v18241 v19081 v27432 v27741 v24547 v32073 v27518 v32240 \
    v27530 v32247 v38278 v38523;v05477 v08331 v09611 v10042;v16344 v17696 v18244 v19091 v18250 v19\
    096 v27439 v27752 v24556 v32072 v27544 v32239 v27541 v32245 v38276 v38521;v05489 v08324 v0956\
    5 v09937;v16346 v17695 v18245 v19090 v18245 v19090 v27437 v27750 v24559 v32071 v27548 v32238 v\
    27548 v32238 v38275 v38520"

/-- Consecutive entries of Row016From000Witnesses, part 0. -/
noncomputable def Row016From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;;;v16043/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Mas\
    kMov\
    es.Part0001.maskMove189 v16479/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove220 v16960/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove248 v18543/EN.Certificate.ReplayGluingRows.Block088.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v16960/EN.Certificate.ReplayGluingRows.Block08\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v18543/EN.Certificate.ReplayGluingRows\
    .Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove289 v24213/EN.Certificate.ReplayGl\
    uingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove303 v26429/EN.Certificate.\
    ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove322 v17278/EN.Cert\
    ificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v24269\
    /EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove36\
    3 v19506/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove386 v26719/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove396 v19506/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove408 v26719/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove420 v26984/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove431 v36780/EN.Certificate.ReplayGluingRows.Block088.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove449;v04237/EN.Certificate.ReplayGluingRows.Block\
    088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove60 v05849/EN.Certificate.ReplayGluingRow\
    s.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove121 v06276/EN.Certificate.ReplayG\
    luingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove172 v08732/EN.Certificate\
    .ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove182;v16036/EN.Cer\
    tificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove192 v1647\
    0/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove2\
    23 v16938/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove249 v18517/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0002.maskMove263 v16559/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0002.maskMove276 v17796/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0002.maskMove290 v22187/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0002.maskMove304 v22761/EN.Certificate.ReplayGluingRows.Block088.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0002.maskMove323 v17122/EN.Certificate.ReplayGluingRows.Bloc\
    k088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v22333/EN.Certificate.ReplayGluingR\
    ows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove366 v19112/EN.Certificate.Repla\
    yGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove387 v26167/EN.Certifica\
    te.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove397 v18721/EN.C\
    ertificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove410 v22\
    971/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMov\
    e421 v26290/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003\
    .maskMove434 v30529/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0003.maskMove450;v04228/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove61 v05840/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove122 v06269/EN.Certificate.ReplayGluingRows.Block088.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove172 v08725/EN.Certificate.ReplayGluingRows.Block088.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove182;v16034/EN.Certificate.ReplayGluingRows.Blo\
    ck088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove192 v16468/EN.Certificate.ReplayGluing\
    Rows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove223 v16936/EN.Certificate.Repl\
    ayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove249 v18515/EN.Certific\
    ate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove263 v16558/EN.\
    Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove276 v1\
    7795/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve290 v22184/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove304 v22757/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove323 v17119/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove340 v22329/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove366 v19109/EN.Certificate.ReplayGluingRows.Block088.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove387 v26164/EN.Certificate.ReplayGluingRows.Block088.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove397 v18717/EN.Certificate.ReplayGluingRows.B\
    lock088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove410 v22967/EN.Certificate.ReplayGlui\
    ngRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove421 v26285/EN.Certificate.Re\
    playGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove434 v30522/EN.Certif\
    icate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove450;v04221/E\
    N.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove61 v\
    05833/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove122 v06220/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove172 v08669/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0001.maskMove182;v16033/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0001.maskMove192 v16467/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove223 v16935/EN.Certificate.ReplayGluingRows.Block088.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove249 v18513/EN.Certificate.ReplayGluingRows.Block088\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove263 v16551/EN.Certificate.ReplayGluingRows.\
    Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove276 v17787/EN.Certificate.ReplayGlu\
    ingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove290 v22182/EN.Certificate.R\
    eplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove304 v22755/EN.Certi\
    ficate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove323 v17118/\
    EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove34\
    0 v22327/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove366 v19108/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove387 v26163/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove397 v18710/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove410 v22956/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove421 v26284/EN.Certificate.ReplayGluingRows.Block088.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove434 v30520/EN.Certificate.ReplayGluingRows.Block\
    088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove450;v16034/EN.Certificate.ReplayGluingRo\
    ws.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove194 v16468/EN.Certificate.Replay\
    GluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove225 v16934/EN.Certificat\
    e.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove249 v18514/EN.Ce\
    rtificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove263 v165\
    58/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    277 v17795/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove291 v22183/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove304 v22756/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove323 v17112/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove340 v22328/EN.Certificate.ReplayGluingRows.Block088.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove366 v19099/EN.Certificate.ReplayGluingRows.Block088.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove387 v26162/EN.Certificate.ReplayGluingRows.Blo\
    ck088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove397 v18716/EN.Certificate.ReplayGluing\
    Rows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove409 v22966/EN.Certificate.Repl\
    ayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove421 v26283/EN.Certific\
    ate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove433 v30521/EN.\
    Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove450;v1\
    6093/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve197 v17241/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove228 v17242/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove251 v19339/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove265 v17331/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove278 v19618/EN.Certificate.ReplayGluingRows.Block088.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove292 v24336/EN.Certificate.ReplayGluingRows.Block088.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove305 v26853/EN.Certificate.ReplayGluingRows.B\
    lock088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove324 v17334/EN.Certificate.ReplayGlui\
    ngRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove342 v24338/EN.Certificate.Re\
    playGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove368 v19621/EN.Certif\
    icate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove388 v26855/E\
    N.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove398 \
    v19739/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move411 v27075/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove422 v27077/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove435 v36877/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove451;v16091/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove197 v17239/EN.Certificate.ReplayGluingRows.Block088.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove228 v17239/EN.Certificate.ReplayGluingRows.Block08\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v19337/EN.Certificate.ReplayGluingRows\
    .Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove265 v17330/EN.Certificate.ReplayGl\
    uingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 v19617/EN.Certificate.\
    ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove292 v24335/EN.Cert\
    ificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove305 v26852\
    /EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove32\
    4 v17330/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove342 v24335/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove368 v19617/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove388 v26852/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove398 v19737/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove411 v27074/EN.Certificate.ReplayGluingRows.Block088.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove422 v27074/EN.Certificate.ReplayGluingRows.Block\
    088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove435 v36876/EN.Certificate.ReplayGluingRo\
    ws.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove451;v16090/EN.Certificate.Replay\
    GluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove197 v17237/EN.Certificat\
    e.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove228 v17238/EN.Ce\
    rtificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v193\
    36/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    265 v17322/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove278 v19606/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove292 v24326/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove305 v26840/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove324 v17329/EN.Certificate.ReplayGluingRows.Block088.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove342 v24334/EN.Certificate.ReplayGluingRows.Block088.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove368 v19616/EN.Certificate.ReplayGluingRows.Blo\
    ck088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove388 v26851/EN.Certificate.ReplayGluing\
    Rows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove398 v19728/EN.Certificate.Repl\
    ayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove411 v27054/EN.Certific\
    ate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove422 v27064/EN.\
    Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove435 v3\
    6865/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve451;v05441/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove86 v08266/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove148 v09532/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove175 v09846/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove184;v16337/EN.Certificate.ReplayGluingRows.Block088.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0001.maskMove210 v17684/EN.Certificate.ReplayGluingRows.Block088.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove240 v18227/EN.Certificate.ReplayGluingRows.Bl\
    ock088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove258 v19066/EN.Certificate.ReplayGluin\
    gRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove271 v18223/EN.Certificate.Rep\
    layGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove284 v19060/EN.Certifi\
    cate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove297 v27425/EN\
    .Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove312 v\
    27733/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskM\
    ove330 v24552/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    02.maskMove351 v32060/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0002.maskMove378 v27539/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0003.maskMove392 v32242/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0003.maskMove403 v27523/EN.Certificate.ReplayGluingRows.Block088.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0003.maskMove415 v32214/EN.Certificate.ReplayGluingRows.Block088\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove427 v38259/EN.Certificate.ReplayGluingRows.\
    Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove441 v38498/EN.Certificate.ReplayGlu\
    ingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove457"

/-- Consecutive entries of Row016From000Witnesses, part 1. -/
noncomputable def Row016From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v16342/EN.Certificate.R\
    eplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove211 v17689/EN.Certi\
    ficate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v18233/\
    EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove25\
    8 v19073/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove271 v18241/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove284 v19081/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove297 v27432/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove312 v27741/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove330 v24547/EN.Certificate.ReplayGluingRows.Block088.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove352 v32073/EN.Certificate.ReplayGluingRows.Block\
    088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove380 v27518/EN.Certificate.ReplayGluingRo\
    ws.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove392 v32240/EN.Certificate.Replay\
    GluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove403 v27530/EN.Certificat\
    e.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove415 v32247/EN.Ce\
    rtificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove427 v382\
    78/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    442 v38523/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove458;v05477/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove86 v08331/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0001.maskMove149 v09611/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0001.maskMove175 v10042/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0001.maskMove184;v16344/EN.Certificate.ReplayGluingRows.Block088.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove210 v17696/EN.Certificate.ReplayGluingRows.Bloc\
    k088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v18244/EN.Certificate.ReplayGluingR\
    ows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove258 v19091/EN.Certificate.Repla\
    yGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove271 v18250/EN.Certifica\
    te.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove284 v19096/EN.C\
    ertificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove297 v27\
    439/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMov\
    e313 v27752/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002\
    .maskMove331 v24556/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0002.maskMove351 v32072/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0002.maskMove379 v27544/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0003.maskMove392 v32239/EN.Certificate.ReplayGluingRows.Block088.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0003.maskMove403 v27541/EN.Certificate.ReplayGluingRows.Block088.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove415 v32245/EN.Certificate.ReplayGluingRows.Bl\
    ock088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove427 v38276/EN.Certificate.ReplayGluin\
    gRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove442 v38521/EN.Certificate.Rep\
    layGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove458;v05489/EN.Certifi\
    cate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove86 v08324/EN.\
    Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove149 v0\
    9565/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve175 v09937/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove184;v16346/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove210 v17695/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove241 v18245/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove258 v19090/EN.Certificate.ReplayGluingRows.Block088.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove271 v18245/EN.Certificate.ReplayGluingRows.Block088.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove284 v19090/EN.Certificate.ReplayGluingRows.B\
    lock088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove297 v27437/EN.Certificate.ReplayGlui\
    ngRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove312 v27750/EN.Certificate.Re\
    playGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove330 v24559/EN.Certif\
    icate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove351 v32071/E\
    N.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove379 \
    v27548/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move392 v32238/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove403 v27548/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove415 v32238/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove427 v38275/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove441 v38520/EN.Certificate.ReplayGluingRows.Block088.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove457"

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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
    ";;;;;;;;;;;;;;;;;v01445 v02275;v04126 v04641 v05664 v06633;v01408 v02201;v04115 v04619 v05629 \
    v06570;v01371 v02148;v04097 v04595 v05566 v06493;v04115 v04619 v05601 v06535;v04371 v06778 v06\
    785 v09317;v04359 v06753 v06753 v09283;v04348 v06695 v06728 v09243;v02537 v02742;v05419 v0823\
    6 v09516 v09829;v05425 v08241 v09523 v09836;v02548 v02755;v05432 v08269 v09530 v09850;v02543 v\
    02682;v05439 v08262 v09529 v09843"

/-- The serialization and relabeling witnesses for row 017 from column 000. -/
noncomputable def Row017From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;v01445/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove0 v02275/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove35;v04126/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove63 v04641/EN.Certificate.ReplayGluingRows.Block088.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove99 v05664/EN.Certificate.ReplayGluingRows.Block088.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove124 v06633/EN.Certificate.ReplayGluingRows.Blo\
    ck088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove157;v01408/EN.Certificate.ReplayGluing\
    Rows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove0 v02201/EN.Certificate.Replay\
    GluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove35;v04115/EN.Certificate\
    .ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove63 v04619/EN.Cert\
    ificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove99 v05629/\
    EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove12\
    4 v06570/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove157;v01371/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove1 v02148/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove36;v04097/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove64 v04595/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove100 v05566/EN.Certificate.ReplayGluingRows.Block088.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0000.maskMove124 v06493/EN.Certificate.ReplayGluingRows.Block088.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove157;v04115/EN.Certificate.ReplayGluingRows.B\
    lock088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove65 v04619/EN.Certificate.ReplayGluin\
    gRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove101 v05601/EN.Certificate.Rep\
    layGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove124 v06535/EN.Certifi\
    cate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove157;v04371/EN\
    .Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove68 v0\
    6778/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve102 v06785/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove127 v09317/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove158;v04359/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove68 v06753/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove102 v06753/EN.Certificate.ReplayGluingRows.Block088.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove127 v09283/EN.Certificate.ReplayGluingRows.Block088.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove158;v04348/EN.Certificate.ReplayGluingRows.Bl\
    ock088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove69 v06695/EN.Certificate.ReplayGluing\
    Rows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove103 v06728/EN.Certificate.Repl\
    ayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove127 v09243/EN.Certific\
    ate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove158;v02537/EN.\
    Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove15 v02\
    742/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
    e42;v05419/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove80 v08236/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove113 v09516/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0001.maskMove143 v09829/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0001.maskMove168;v05425/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove80 v08241/EN.Certificate.ReplayGluingRows.Block088.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove113 v09523/EN.Certificate.ReplayGluingRows.Block\
    088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove143 v09836/EN.Certificate.ReplayGluingRo\
    ws.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove168;v02548/EN.Certificate.Replay\
    GluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove17 v02755/EN.Certificate\
    .ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove42;v05432/EN.Cert\
    ificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove80 v08269/\
    EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove11\
    3 v09530/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove143 v09850/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove168;v02543/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove21 v02682/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove41;v05439/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove80 v08262/EN.Certificate.ReplayGluingRows.Block088.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove113 v09529/EN.Certificate.ReplayGluingRows.Block088\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove144 v09843/EN.Certificate.ReplayGluingRows.\
    Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove168"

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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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

end EN.Certificate.ReplayGluingRows.Block088.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block088.Rows016From000

open EN.Certificate.ReplayGluingRows.Block088
    EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 018 starting at column 000. -/
noncomputable def Row018From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;v16000 v16165 v16372 v16612 v16372 v16612 v18273 v18705 v16831 v21732 v1834\
    1 v22324 v18341 v22324 v25723 v25955;v04115 v04619 v05643 v06584;v15998 v16161 v16367 v16603 v\
    16369 v16605 v18269 v18698 v16828 v21725 v18331 v22309 v18332 v22310 v25715 v25943;v04097 v045\
    95 v05538 v06458;v15995 v16157 v16357 v16591 v16353 v16586 v18259 v18686 v16825 v21721 v18320 \
    v22296 v18314 v22289 v25703 v25929;v15998 v16161 v16362 v16597 v16369 v16605 v18266 v18694 v16\
    819 v21714 v18305 v22279 v18327 v22304 v25711 v25938;v16074 v16635 v16636 v17888 v17191 v1877\
    9 v22387 v23063 v17194 v22393 v18789 v23072 v19286 v26365 v26377 v30626;v16072 v16631 v16631 v\
    17883 v17188 v18774 v22383 v23052 v17188 v22383 v18774 v23052 v19282 v26359 v26359 v30614;v160\
    69 v16621 v16626 v17876 v17171 v18744 v22363 v23018 v17184 v22372 v18761 v23037 v19272 v26325 \
    v26335 v30596;v05476 v06378 v07590 v07777;v16897 v18453 v22168 v22741 v18963 v20038 v23652 v23\
    701 v24858 v28462 v28474 v31402 v27759 v29707 v33314 v33538;v16904 v18458 v22176 v22750 v1896\
    9 v20062 v23663 v23724 v24858 v28474 v28462 v31402 v27767 v29749 v33332 v33580;v05440 v06294 v\
    07620 v07857;v16900 v18442 v22157 v22723 v18970 v20059 v23659 v23719 v24861 v28456 v28449 v313\
    90 v27769 v29746 v33328 v33573;v05488 v06392 v07619 v07818;v16907 v18460 v22172 v22745 v18972 \
    v20051 v23659 v23709 v24866 v28471 v28476 v31405 v27777 v29731 v33328 v33555"

/-- Consecutive entries of Row018From000Witnesses, part 0. -/
noncomputable def Row018From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;;;;;v16000/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.M\
    askM\
    oves.Part0001.maskMove199 v16165/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove230 v16372/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove252 v16612/EN.Certificate.ReplayGluingRows.Block088.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove266 v16372/EN.Certificate.ReplayGluingRows.Block\
    088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove279 v16612/EN.Certificate.ReplayGluingRo\
    ws.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove293 v18273/EN.Certificate.Replay\
    GluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove307 v18705/EN.Certificat\
    e.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v16831/EN.Ce\
    rtificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove344 v217\
    32/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    370 v18341/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove389 v22324/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove399 v18341/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove412 v22324/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove423 v25723/EN.Certificate.ReplayGluingRows.Block088.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove437 v25955/EN.Certificate.ReplayGluingRows.Block088.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453;v04115/EN.Certificate.ReplayGluingRows.Blo\
    ck088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove66 v04619/EN.Certificate.ReplayGluingR\
    ows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove125 v05643/EN.Certificate.Repla\
    yGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove173 v06584/EN.Certifica\
    te.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove183;v15998/EN.C\
    ertificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove199 v16\
    161/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMov\
    e230 v16367/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001\
    .maskMove252 v16603/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0002.maskMove266 v16369/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0002.maskMove279 v16605/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0002.maskMove293 v18269/EN.Certificate.ReplayGluingRows.Block088.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0002.maskMove306 v18698/EN.Certificate.ReplayGluingRows.Block088.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v16828/EN.Certificate.ReplayGluingRows.Bl\
    ock088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove344 v21725/EN.Certificate.ReplayGluin\
    gRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove370 v18331/EN.Certificate.Rep\
    layGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v22309/EN.Certifi\
    cate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove399 v18332/EN\
    .Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove412 v\
    22310/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskM\
    ove423 v25715/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    03.maskMove436 v25943/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0003.maskMove452;v04097/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove67 v04595/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove126 v05538/EN.Certificate.ReplayGluingRows.Block088.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove173 v06458/EN.Certificate.ReplayGluingRows.Block088.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove183;v15995/EN.Certificate.ReplayGluingRows.B\
    lock088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove201 v16157/EN.Certificate.ReplayGlui\
    ngRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove232 v16357/EN.Certificate.Re\
    playGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v16591/EN.Certif\
    icate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove266 v16353/E\
    N.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove279 \
    v16586/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move293 v18259/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove307 v18686/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove326 v16825/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove346 v21721/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove372 v18320/EN.Certificate.ReplayGluingRows.Block088.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v22296/EN.Certificate.ReplayGluingRows.Block08\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove399 v18314/EN.Certificate.ReplayGluingRows\
    .Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove412 v22289/EN.Certificate.ReplayGl\
    uingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove423 v25703/EN.Certificate.\
    ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove437 v25929/EN.Cert\
    ificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453;v15998\
    /EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove20\
    2 v16161/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove233 v16362/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove252 v16597/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove266 v16369/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove280 v16605/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove294 v18266/EN.Certificate.ReplayGluingRows.Block088.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove307 v18694/EN.Certificate.ReplayGluingRows.Block\
    088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v16819/EN.Certificate.ReplayGluingRo\
    ws.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove345 v21714/EN.Certificate.Replay\
    GluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove371 v18305/EN.Certificat\
    e.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v22279/EN.Ce\
    rtificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove399 v183\
    27/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    412 v22304/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove423 v25711/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove437 v25938/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove453;v16074/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove204 v16635/EN.Certificate.ReplayGluingRows.Block088.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove235 v16636/EN.Certificate.ReplayGluingRows.Block088.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v17888/EN.Certificate.ReplayGluingRows.Blo\
    ck088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v17191/EN.Certificate.ReplayGluing\
    Rows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v18779/EN.Certificate.Repl\
    ayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 v22387/EN.Certific\
    ate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove308 v23063/EN.\
    Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove327 v1\
    7194/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve347 v22393/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove373 v18789/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove390 v23072/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove400 v19286/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove413 v26365/EN.Certificate.ReplayGluingRows.Block088.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove424 v26377/EN.Certificate.ReplayGluingRows.Block088.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove438 v30626/EN.Certificate.ReplayGluingRows.B\
    lock088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove454;v16072/EN.Certificate.ReplayGlui\
    ngRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove204 v16631/EN.Certificate.Re\
    playGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v16631/EN.Certif\
    icate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v17883/E\
    N.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 \
    v17188/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move281 v18774/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove295 v22383/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove308 v23052/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove327 v17188/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove347 v22383/EN.Certificate.ReplayGluingRows.Block088.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove373 v18774/EN.Certificate.ReplayGluingRows.Block08\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove390 v23052/EN.Certificate.ReplayGluingRows\
    .Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove400 v19282/EN.Certificate.ReplayGl\
    uingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove413 v26359/EN.Certificate.\
    ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove424 v26359/EN.Cert\
    ificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove438 v30614\
    /EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove45\
    4;v16069/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove205 v16621/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove236 v16626/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove254 v17876/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove268 v17171/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove281 v18744/EN.Certificate.ReplayGluingRows.Block088.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 v22363/EN.Certificate.ReplayGluingRows.Block\
    088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove308 v23018/EN.Certificate.ReplayGluingRo\
    ws.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove327 v17184/EN.Certificate.Replay\
    GluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove348 v22372/EN.Certificat\
    e.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove374 v18761/EN.Ce\
    rtificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove390 v230\
    37/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    400 v19272/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove413 v26325/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove424 v26335/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove438 v30596/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove454;v05476/EN.Certificate.ReplayGluingRows.Block088.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove88 v06378/EN.Certificate.ReplayGluingRows.Block088.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove150 v07590/EN.Certificate.ReplayGluingRows.Bloc\
    k088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove177 v07777/EN.Certificate.ReplayGluingR\
    ows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove185;v16897/EN.Certificate.Repla\
    yGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove214 v18453/EN.Certifica\
    te.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v22168/EN.C\
    ertificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove259 v22\
    741/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMov\
    e272 v18963/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002\
    .maskMove285 v20038/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0002.maskMove298 v23652/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0002.maskMove316 v23701/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0002.maskMove332 v24858/EN.Certificate.ReplayGluingRows.Block088.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0002.maskMove356 v28462/EN.Certificate.ReplayGluingRows.Block088.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove381 v28474/EN.Certificate.ReplayGluingRows.Bl\
    ock088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove393 v31402/EN.Certificate.ReplayGluin\
    gRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove405 v27759/EN.Certificate.Rep\
    layGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove416 v29707/EN.Certifi\
    cate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove428 v33314/EN\
    .Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove444 v\
    33538/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskM\
    ove459;v16904/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove214 v18458/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0001.maskMove243 v22176/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0002.maskMove259 v22750/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0002.maskMove272 v18969/EN.Certificate.ReplayGluingRows.Block088.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0002.maskMove285 v20062/EN.Certificate.ReplayGluingRows.Block088\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove298 v23663/EN.Certificate.ReplayGluingRows.\
    Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v23724/EN.Certificate.ReplayGlu\
    ingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove332 v24858/EN.Certificate.R\
    eplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove355 v28474/EN.Certi\
    ficate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove381 v28462/\
    EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove39\
    3 v31402/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove404 v27767/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove416 v29749/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove428 v33332/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove443 v33580/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove459;v05440/EN.Certificate.ReplayGluingRows.Block088.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove88 v06294/EN.Certificate.ReplayGluingRows.Block0\
    88.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove150 v07620/EN.Certificate.ReplayGluingRow\
    s.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove176 v07857/EN.Certificate.ReplayG\
    luingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove185"

/-- Consecutive entries of Row018From000Witnesses, part 1. -/
noncomputable def Row018From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v16900/EN.Certificate\
    .ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove215 v18442/EN.Cer\
    tificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v2215\
    7/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove2\
    59 v22723/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.m\
    askMove272 v18970/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0002.maskMove285 v20059/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0002.maskMove298 v23659/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0002.maskMove314 v23719/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0002.maskMove332 v24861/EN.Certificate.ReplayGluingRows.Block088.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0002.maskMove357 v28456/EN.Certificate.ReplayGluingRows.Bloc\
    k088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove381 v28449/EN.Certificate.ReplayGluingR\
    ows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove393 v31390/EN.Certificate.Repla\
    yGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove404 v27769/EN.Certifica\
    te.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove417 v29746/EN.C\
    ertificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove428 v33\
    328/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMov\
    e443 v33573/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003\
    .maskMove459;v05488/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove89 v06392/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove150 v07619/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove177 v07818/EN.Certificate.ReplayGluingRows.Block088.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove185;v16907/EN.Certificate.ReplayGluingRows.Block088.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove214 v18460/EN.Certificate.ReplayGluingRows.Blo\
    ck088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v22172/EN.Certificate.ReplayGluing\
    Rows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove259 v22745/EN.Certificate.Repl\
    ayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v18972/EN.Certific\
    ate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove285 v20051/EN.\
    Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove298 v2\
    3659/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve316 v23709/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove332 v24866/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove355 v28471/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove381 v28476/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove393 v31405/EN.Certificate.ReplayGluingRows.Block088.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove405 v27777/EN.Certificate.ReplayGluingRows.Block088.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove416 v29731/EN.Certificate.ReplayGluingRows.B\
    lock088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove428 v33328/EN.Certificate.ReplayGlui\
    ngRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove444 v33555/EN.Certificate.Re\
    playGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove459"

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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template46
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template47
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template46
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template47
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template46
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template46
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template48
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template48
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template48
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template49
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template50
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template50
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template49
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template50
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template49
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template50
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
    ";;;;;;;;;;;;;;;;;;;v01387 v02164;v04103 v04601 v05622 v06556;v01329 v02085;v04085 v04577 v0555\
    9 v06479;v04108 v04606 v05594 v06521;v04359 v06753 v06759 v09297;v04353 v06746 v06746 v09277;v\
    04335 v06681 v06721 v09236;v02551 v02758;v05433 v08271 v09563 v10004;v05457 v08293 v09589 v100\
    25;v02523 v02776;v05469 v08334 v09603 v10046;v02531 v02703;v05475 v08329 v09609 v10039"

/-- The serialization and relabeling witnesses for row 019 from column 000. -/
noncomputable def Row019From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;v01387/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove0 v02164/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove35;v04103/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove63 v04601/EN.Certificate.ReplayGluingRows.Block088.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove99 v05622/EN.Certificate.ReplayGluingRows.Block088.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove124 v06556/EN.Certificate.ReplayGluingRows.B\
    lock088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove157;v01329/EN.Certificate.ReplayGlui\
    ngRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove1 v02085/EN.Certificate.Repl\
    ayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove36;v04085/EN.Certifica\
    te.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove64 v04577/EN.Ce\
    rtificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove100 v055\
    59/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    124 v06479/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove157;v04108/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove63 v04606/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove99 v05594/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove124 v06521/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove157;v04359/EN.Certificate.ReplayGluingRows.Block088.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove69 v06753/EN.Certificate.ReplayGluingRows.Block0\
    88.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove103 v06759/EN.Certificate.ReplayGluingRow\
    s.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove127 v09297/EN.Certificate.ReplayG\
    luingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove158;v04353/EN.Certificate\
    .ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove68 v06746/EN.Cert\
    ificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove102 v06746\
    /EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove12\
    7 v09277/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove158;v04335/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove69 v06681/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove103 v06721/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove127 v09236/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove158;v02551/EN.Certificate.ReplayGluingRows.Block088.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove14 v02758/EN.Certificate.ReplayGluingRows.Block08\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove41;v05433/EN.Certificate.ReplayGluingRows.\
    Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove79 v08271/EN.Certificate.ReplayGlui\
    ngRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove112 v09563/EN.Certificate.Re\
    playGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove143 v10004/EN.Certif\
    icate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove168;v05457/E\
    N.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove80 v\
    08293/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove113 v09589/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove143 v10025/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0001.maskMove168;v02523/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove17 v02776/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove42;v05469/EN.Certificate.ReplayGluingRows.Block088.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove80 v08334/EN.Certificate.ReplayGluingRows.Block088.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove113 v09603/EN.Certificate.ReplayGluingRows.Blo\
    ck088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove143 v10046/EN.Certificate.ReplayGluing\
    Rows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove168;v02531/EN.Certificate.Repl\
    ayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove19 v02703/EN.Certifica\
    te.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove41;v05475/EN.Ce\
    rtificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove80 v0832\
    9/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove1\
    12 v09609/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove144 v10039/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0001.maskMove168"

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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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

end EN.Certificate.ReplayGluingRows.Block088.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block088.Rows016From000

open EN.Certificate.ReplayGluingRows.Block088
    EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 020 starting at column 000. -/
noncomputable def Row020From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;v15996 v16158 v16365 v16600 v16365 v16600 v18268 v18696 v16827 v21722 v183\
    28 v22305 v18328 v22305 v25713 v25940;v04085 v04577 v05517 v06430;v15993 v16154 v16356 v16589 \
    v16350 v16582 v18256 v18682 v16823 v21717 v18317 v22292 v18310 v22284 v25699 v25924;v15997 v16\
    159 v16361 v16595 v16366 v16601 v18263 v18690 v16818 v21711 v18302 v22275 v18323 v22299 v2570\
    7 v25933;v16072 v16631 v16632 v17885 v17187 v18771 v22381 v23050 v17188 v22383 v18775 v23054 v\
    19281 v26355 v26358 v30612;v16070 v16629 v16629 v17881 v17186 v18770 v22380 v23048 v17186 v223\
    80 v18770 v23048 v19280 v26354 v26354 v30610;v16067 v16619 v16625 v17875 v17169 v18740 v22360 \
    v23014 v17181 v22368 v18757 v23033 v19269 v26320 v26330 v30589;v05433 v06280 v07584 v07771;v16\
    899 v18441 v22155 v22721 v18965 v20037 v23651 v23700 v24860 v28451 v28447 v31388 v27761 v2970\
    5 v33310 v33534;v16901 v18443 v22158 v22725 v18974 v20060 v23660 v23721 v24859 v28454 v28444 v\
    31385 v27768 v29745 v33325 v33571;v05414 v06259 v07598 v07844;v16896 v18439 v22153 v22718 v189\
    77 v20057 v23655 v23717 v24856 v28450 v28442 v31382 v27766 v29744 v33323 v33569;v05447 v06287 \
    v07610 v07804;v16902 v18445 v22156 v22722 v18980 v20049 v23657 v23707 v24863 v28453 v28448 v31\
    389 v27771 v29729 v33324 v33551"

/-- The serialization and relabeling witnesses for row 020 from column 000. -/
noncomputable def Row020From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;v15996/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove199 v16158/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove230 v16365/EN.Certificate.ReplayGluingRows.Block088.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove252 v16600/EN.Certificate.ReplayGluingRows.Block088.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove266 v16365/EN.Certificate.ReplayGluingRows.Blo\
    ck088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove279 v16600/EN.Certificate.ReplayGluing\
    Rows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove293 v18268/EN.Certificate.Repl\
    ayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove307 v18696/EN.Certific\
    ate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v16827/EN.\
    Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove344 v2\
    1722/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve370 v18328/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove389 v22305/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove399 v18328/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove412 v22305/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove423 v25713/EN.Certificate.ReplayGluingRows.Block088.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove437 v25940/EN.Certificate.ReplayGluingRows.Block088.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453;v04085/EN.Certificate.ReplayGluingRows.B\
    lock088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove67 v04577/EN.Certificate.ReplayGluin\
    gRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove126 v05517/EN.Certificate.Rep\
    layGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove173 v06430/EN.Certifi\
    cate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove183;v15993/EN\
    .Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove201 v\
    16154/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
    ove232 v16356/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove252 v16589/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0002.maskMove266 v16350/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0002.maskMove279 v16582/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0002.maskMove293 v18256/EN.Certificate.ReplayGluingRows.Block088.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0002.maskMove307 v18682/EN.Certificate.ReplayGluingRows.Block088\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v16823/EN.Certificate.ReplayGluingRows.\
    Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove346 v21717/EN.Certificate.ReplayGlu\
    ingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove372 v18317/EN.Certificate.R\
    eplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v22292/EN.Certi\
    ficate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove399 v18310/\
    EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove41\
    2 v22284/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove423 v25699/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove437 v25924/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove453;v15997/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove200 v16159/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove231 v16361/EN.Certificate.ReplayGluingRows.Block088.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v16595/EN.Certificate.ReplayGluingRows.Block\
    088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove266 v16366/EN.Certificate.ReplayGluingRo\
    ws.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove279 v16601/EN.Certificate.Replay\
    GluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove293 v18263/EN.Certificat\
    e.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove307 v18690/EN.Ce\
    rtificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v168\
    18/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    345 v21711/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove371 v18302/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove389 v22275/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove399 v18323/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove412 v22299/EN.Certificate.ReplayGluingRows.Block088.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove423 v25707/EN.Certificate.ReplayGluingRows.Block088.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove437 v25933/EN.Certificate.ReplayGluingRows.Blo\
    ck088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453;v16072/EN.Certificate.ReplayGluing\
    Rows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove205 v16631/EN.Certificate.Repl\
    ayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v16632/EN.Certific\
    ate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v17885/EN.\
    Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v1\
    7187/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve281 v18771/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove295 v22381/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove308 v23050/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove327 v17188/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove348 v22383/EN.Certificate.ReplayGluingRows.Block088.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove374 v18775/EN.Certificate.ReplayGluingRows.Block088.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove390 v23054/EN.Certificate.ReplayGluingRows.B\
    lock088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove400 v19281/EN.Certificate.ReplayGlui\
    ngRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove413 v26355/EN.Certificate.Re\
    playGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove424 v26358/EN.Certif\
    icate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove438 v30612/E\
    N.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove454;\
    v16070/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move204 v16629/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove235 v16629/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove254 v17881/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove268 v17186/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove281 v18770/EN.Certificate.ReplayGluingRows.Block088.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 v22380/EN.Certificate.ReplayGluingRows.Block08\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove308 v23048/EN.Certificate.ReplayGluingRows\
    .Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove327 v17186/EN.Certificate.ReplayGl\
    uingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove347 v22380/EN.Certificate.\
    ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove373 v18770/EN.Cert\
    ificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove390 v23048\
    /EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove40\
    0 v19280/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove413 v26354/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove424 v26354/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove438 v30610/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove454;v16067/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove205 v16619/EN.Certificate.ReplayGluingRows.Block088.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v16625/EN.Certificate.ReplayGluingRows.Block\
    088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v17875/EN.Certificate.ReplayGluingRo\
    ws.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v17169/EN.Certificate.Replay\
    GluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v18740/EN.Certificat\
    e.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 v22360/EN.Ce\
    rtificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove308 v230\
    14/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    327 v17181/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove348 v22368/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove374 v18757/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove390 v23033/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove400 v19269/EN.Certificate.ReplayGluingRows.Block088.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove413 v26320/EN.Certificate.ReplayGluingRows.Block088.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove424 v26330/EN.Certificate.ReplayGluingRows.Blo\
    ck088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove438 v30589/EN.Certificate.ReplayGluing\
    Rows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove454;v05433/EN.Certificate.Repl\
    ayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove88 v06280/EN.Certifica\
    te.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove150 v07584/EN.C\
    ertificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove177 v07\
    771/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMov\
    e185;v16899/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001\
    .maskMove215 v18441/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove243 v22155/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0002.maskMove259 v22721/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0002.maskMove272 v18965/EN.Certificate.ReplayGluingRows.Block088.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0002.maskMove285 v20037/EN.Certificate.ReplayGluingRows.Block088.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove298 v23651/EN.Certificate.ReplayGluingRows.Bl\
    ock088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove316 v23700/EN.Certificate.ReplayGluin\
    gRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove332 v24860/EN.Certificate.Rep\
    layGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove357 v28451/EN.Certifi\
    cate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove381 v28447/EN\
    .Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove393 v\
    31388/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskM\
    ove404 v27761/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    03.maskMove416 v29705/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0003.maskMove428 v33310/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0003.maskMove444 v33534/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0003.maskMove459;v16901/EN.Certificate.ReplayGluingRows.Block088.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove215 v18443/EN.Certificate.ReplayGluingRows.Block088\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v22158/EN.Certificate.ReplayGluingRows.\
    Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove259 v22725/EN.Certificate.ReplayGlu\
    ingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v18974/EN.Certificate.R\
    eplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove285 v20060/EN.Certi\
    ficate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove298 v23660/\
    EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove31\
    4 v23721/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove332 v24859/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove357 v28454/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove381 v28444/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove393 v31385/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove404 v27768/EN.Certificate.ReplayGluingRows.Block088.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove417 v29745/EN.Certificate.ReplayGluingRows.Block\
    088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove428 v33325/EN.Certificate.ReplayGluingRo\
    ws.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove443 v33571/EN.Certificate.Replay\
    GluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove459;v05414/EN.Certificat\
    e.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove88 v06259/EN.Cer\
    tificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove150 v0759\
    8/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove1\
    76 v07844/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove185;v16896/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0001.maskMove215 v18439/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0001.maskMove243 v22153/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0002.maskMove259 v22718/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0002.maskMove272 v18977/EN.Certificate.ReplayGluingRows.Block088.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0002.maskMove285 v20057/EN.Certificate.ReplayGluingRows.Bloc\
    k088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove298 v23655/EN.Certificate.ReplayGluingR\
    ows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v23717/EN.Certificate.Repla\
    yGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove332 v24856/EN.Certifica\
    te.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove357 v28450/EN.C\
    ertificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove381 v28\
    442/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMov\
    e393 v31382/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003\
    .maskMove404 v27766/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0003.maskMove417 v29744/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0003.maskMove428 v33323/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0003.maskMove443 v33569/EN.Certificate.ReplayGluingRows.Block088.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0003.maskMove459;v05447/EN.Certificate.ReplayGluingRows.Block088.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove88 v06287/EN.Certificate.ReplayGluingRows.Blo\
    ck088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove150 v07610/EN.Certificate.ReplayGluing\
    Rows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove177 v07804/EN.Certificate.Repl\
    ayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove185;v16902/EN.Certific\
    ate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove215 v18445/EN.\
    Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v2\
    2156/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve259 v22722/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove272 v18980/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove285 v20049/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove298 v23657/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove314 v23707/EN.Certificate.ReplayGluingRows.Block088.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove332 v24863/EN.Certificate.ReplayGluingRows.Block088.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove357 v28453/EN.Certificate.ReplayGluingRows.B\
    lock088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove381 v28448/EN.Certificate.ReplayGlui\
    ngRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove393 v31389/EN.Certificate.Re\
    playGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove404 v27771/EN.Certif\
    icate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove417 v29729/E\
    N.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove428 \
    v33324/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move443 v33551/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove459"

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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template46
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template47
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template46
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template46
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template48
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template48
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template48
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template49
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template50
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template50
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template49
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template50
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template49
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template50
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
    ";;;;;;;;;;;;;;;;;;;;;v01308 v02064;v04078 v04570 v05503 v06416;v04085 v04577 v05510 v0642\
      3;v04348 v06695 v06702 v09216;v04335 v06681 v06681 v09196;v04329 v06667 v06674 v09190;v0\
      2548 v02679;v05440 v08264 v09550 v09920;v05464 v08286 v09555 v09927;v02537 v02700;v0547\
      6 v08327 v09569 v09941;v02543 v02666;v05488 v08322 v09562 v09934"

/-- The serialization and relabeling witnesses for row 021 from column 000. -/
noncomputable def Row021From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;v01308/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1\
      b7.MaskMoves.Part0000.maskMove0 v02064/EN.Certificate.ReplayGluingRows.Block088.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0000.maskMove35;v04078/EN.Certificate.ReplayGluingRows.Bloc\
      k088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove63 v04570/EN.Certificate.ReplayGl\
      uingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove99 v05503/EN.Certifi\
      cate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove124 v06\
      416/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
      askMove157;v04085/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMo\
      ves.Part0000.maskMove65 v04577/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0000.maskMove101 v05510/EN.Certificate.ReplayGluingRows.Block088.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove124 v06423/EN.Certificate.ReplayGluingRo\
      ws.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove157;v04348/EN.Certificate.\
      ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove68 v06695/EN\
      .Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
      e102 v06702/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Pa\
      rt0000.maskMove127 v09216/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b\
      7.MaskMoves.Part0001.maskMove158;v04335/EN.Certificate.ReplayGluingRows.Block088.SharedR\
      owsb657caa4c1b7.MaskMoves.Part0000.maskMove68 v06681/EN.Certificate.ReplayGluingRows.Blo\
      ck088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove102 v06681/EN.Certificate.Replay\
      GluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove127 v09196/EN.Cert\
      ificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove158;\
      v04329/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      0.maskMove68 v06667/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Mask\
      Moves.Part0000.maskMove102 v06674/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb65\
      7caa4c1b7.MaskMoves.Part0000.maskMove127 v09190/EN.Certificate.ReplayGluingRows.Block088\
      .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove158;v02548/EN.Certificate.ReplayGluin\
      gRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove20 v02679/EN.Certificat\
      e.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove42;v05440/\
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
      ove79 v08264/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.P\
      art0000.maskMove112 v09550/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1\
      b7.MaskMoves.Part0001.maskMove144 v09920/EN.Certificate.ReplayGluingRows.Block088.Shared\
      Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove168;v05464/EN.Certificate.ReplayGluingRows.B\
      lock088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove79 v08286/EN.Certificate.Repla\
      yGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove113 v09555/EN.Cer\
      tificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove14\
      4 v09927/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      001.maskMove168;v02537/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.M\
      askMoves.Part0000.maskMove18 v02700/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb\
      657caa4c1b7.MaskMoves.Part0000.maskMove42;v05476/EN.Certificate.ReplayGluingRows.Block08\
      8.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove79 v08327/EN.Certificate.ReplayGluin\
      gRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove113 v09569/EN.Certifica\
      te.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove144 v0994\
      1/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mas\
      kMove168;v02543/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMove\
      s.Part0000.maskMove22 v02666/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0000.maskMove42;v05488/EN.Certificate.ReplayGluingRows.Block088.Share\
      dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove80 v08322/EN.Certificate.ReplayGluingRows.B\
      lock088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove113 v09562/EN.Certificate.Repl\
      ayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove144 v09934/EN.Ce\
      rtificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove16\
      8"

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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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

end EN.Certificate.ReplayGluingRows.Block088.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block088.Rows016From000

open EN.Certificate.ReplayGluingRows.Block088
    EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 022 starting at column 000. -/
noncomputable def Row022From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;v15992 v16153 v16348 v16580 v16348 v16580 v18253 v18679 v16822 v21716 v1\
    8308 v22282 v18308 v22282 v25696 v25921;v15993 v16154 v16349 v16581 v16356 v16589 v18255 v1868\
    1 v16817 v21709 v18299 v22272 v18316 v22291 v25698 v25923;v16069 v16621 v16622 v17872 v17182 v\
    18750 v22369 v23026 v17184 v22372 v18754 v23030 v19277 v26348 v26351 v30601;v16067 v16619 v166\
    19 v17869 v17181 v18749 v22368 v23024 v17181 v22368 v18749 v23024 v19276 v26347 v26347 v30599;\
    v16066 v16617 v16618 v17868 v17168 v18737 v22358 v23011 v17180 v22366 v18747 v23022 v19268 v26\
    319 v26329 v30587;v05432 v06238 v07579 v07764;v16900 v18434 v22148 v22713 v18966 v20036 v2365\
    0 v23699 v24861 v28436 v28439 v31379 v27762 v29704 v33308 v33532;v16906 v18436 v22151 v22717 v\
    18975 v20056 v23653 v23716 v24861 v28439 v28436 v31379 v27769 v29741 v33311 v33560;v05419 v062\
    17 v07574 v07831;v16897 v18432 v22146 v22710 v18979 v20054 v23649 v23713 v24858 v28435 v28434 \
    v31377 v27767 v29740 v33307 v33558;v05439 v06245 v07585 v07797;v16907 v18438 v22149 v22714 v18\
    983 v20048 v23651 v23706 v24866 v28438 v28440 v31380 v27776 v29728 v33310 v33549"

/-- The serialization and relabeling witnesses for row 022 from column 000. -/
noncomputable def Row022From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;v15992/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove199 v16153/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove230 v16348/EN.Certificate.ReplayGluingRows.Block088.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v16580/EN.Certificate.ReplayGluingRows.Block088.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove266 v16348/EN.Certificate.ReplayGluingRows.B\
    lock088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove279 v16580/EN.Certificate.ReplayGlui\
    ngRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove293 v18253/EN.Certificate.Re\
    playGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove307 v18679/EN.Certif\
    icate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v16822/E\
    N.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove344 \
    v21716/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move370 v18308/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove389 v22282/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove399 v18308/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove412 v22282/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove423 v25696/EN.Certificate.ReplayGluingRows.Block088.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove437 v25921/EN.Certificate.ReplayGluingRows.Block08\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453;v15993/EN.Certificate.ReplayGluingRows\
    .Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove202 v16154/EN.Certificate.ReplayGl\
    uingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove233 v16349/EN.Certificate.\
    ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v16581/EN.Cert\
    ificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove266 v16356\
    /EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove28\
    0 v16589/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove294 v18255/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove306 v18681/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove325 v16817/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove345 v21709/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove371 v18299/EN.Certificate.ReplayGluingRows.Block088.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v22272/EN.Certificate.ReplayGluingRows.Block\
    088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove399 v18316/EN.Certificate.ReplayGluingRo\
    ws.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove412 v22291/EN.Certificate.Replay\
    GluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove423 v25698/EN.Certificat\
    e.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove436 v25923/EN.Ce\
    rtificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove452;v160\
    69/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    204 v16621/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove235 v16622/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove254 v17872/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove268 v17182/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove281 v18750/EN.Certificate.ReplayGluingRows.Block088.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove295 v22369/EN.Certificate.ReplayGluingRows.Block088.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove308 v23026/EN.Certificate.ReplayGluingRows.Blo\
    ck088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove327 v17184/EN.Certificate.ReplayGluing\
    Rows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove347 v22372/EN.Certificate.Repl\
    ayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove373 v18754/EN.Certific\
    ate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove390 v23030/EN.\
    Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove400 v1\
    9277/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve413 v26348/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove424 v26351/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove438 v30601/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove454;v16067/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove204 v16619/EN.Certificate.ReplayGluingRows.Block088.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v16619/EN.Certificate.ReplayGluingRows.Block088.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v17869/EN.Certificate.ReplayGluingRows.B\
    lock088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v17181/EN.Certificate.ReplayGlui\
    ngRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v18749/EN.Certificate.Re\
    playGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 v22368/EN.Certif\
    icate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove308 v23024/E\
    N.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove327 \
    v17181/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move347 v22368/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove373 v18749/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove390 v23024/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove400 v19276/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove413 v26347/EN.Certificate.ReplayGluingRows.Block088.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove424 v26347/EN.Certificate.ReplayGluingRows.Block08\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove438 v30599/EN.Certificate.ReplayGluingRows\
    .Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove454;v16066/EN.Certificate.ReplayGl\
    uingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove204 v16617/EN.Certificate.\
    ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v16618/EN.Cert\
    ificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v17868\
    /EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove26\
    8 v17168/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove281 v18737/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove295 v22358/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove308 v23011/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove327 v17180/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove347 v22366/EN.Certificate.ReplayGluingRows.Block088.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove373 v18747/EN.Certificate.ReplayGluingRows.Block\
    088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove390 v23022/EN.Certificate.ReplayGluingRo\
    ws.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove400 v19268/EN.Certificate.Replay\
    GluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove413 v26319/EN.Certificat\
    e.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove424 v26329/EN.Ce\
    rtificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove438 v305\
    87/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    454;v05432/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove89 v06238/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0001.maskMove150 v07579/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0001.maskMove177 v07764/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0001.maskMove185;v16900/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0001.maskMove214 v18434/EN.Certificate.ReplayGluingRows.Block088.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v22148/EN.Certificate.ReplayGluingRows.Bloc\
    k088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove259 v22713/EN.Certificate.ReplayGluingR\
    ows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v18966/EN.Certificate.Repla\
    yGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove285 v20036/EN.Certifica\
    te.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove298 v23650/EN.C\
    ertificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v23\
    699/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMov\
    e332 v24861/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002\
    .maskMove356 v28436/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0002.maskMove381 v28439/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0003.maskMove393 v31379/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0003.maskMove405 v27762/EN.Certificate.ReplayGluingRows.Block088.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0003.maskMove416 v29704/EN.Certificate.ReplayGluingRows.Block088.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove428 v33308/EN.Certificate.ReplayGluingRows.Bl\
    ock088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove443 v33532/EN.Certificate.ReplayGluin\
    gRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove459;v16906/EN.Certificate.Rep\
    layGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove215 v18436/EN.Certifi\
    cate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v22151/EN\
    .Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove259 v\
    22717/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskM\
    ove272 v18975/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    02.maskMove285 v20056/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0002.maskMove298 v23653/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0002.maskMove314 v23716/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0002.maskMove332 v24861/EN.Certificate.ReplayGluingRows.Block088.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0002.maskMove355 v28439/EN.Certificate.ReplayGluingRows.Block088\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove381 v28436/EN.Certificate.ReplayGluingRows.\
    Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove393 v31379/EN.Certificate.ReplayGlu\
    ingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove404 v27769/EN.Certificate.R\
    eplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove416 v29741/EN.Certi\
    ficate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove428 v33311/\
    EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove44\
    3 v33560/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove459;v05419/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove89 v06217/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0001.maskMove150 v07574/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove176 v07831/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove185;v16897/EN.Certificate.ReplayGluingRows.Block088.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove215 v18432/EN.Certificate.ReplayGluingRows.Block0\
    88.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v22146/EN.Certificate.ReplayGluingRow\
    s.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove259 v22710/EN.Certificate.ReplayG\
    luingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v18979/EN.Certificate\
    .ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove285 v20054/EN.Cer\
    tificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove298 v2364\
    9/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove3\
    14 v23713/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.m\
    askMove332 v24858/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0002.maskMove357 v28435/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0002.maskMove381 v28434/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0003.maskMove393 v31377/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0003.maskMove404 v27767/EN.Certificate.ReplayGluingRows.Block088.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0003.maskMove417 v29740/EN.Certificate.ReplayGluingRows.Bloc\
    k088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove428 v33307/EN.Certificate.ReplayGluingR\
    ows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove443 v33558/EN.Certificate.Repla\
    yGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove459;v05439/EN.Certifica\
    te.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove89 v06245/EN.Ce\
    rtificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove150 v075\
    85/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    176 v07797/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove185;v16907/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove215 v18438/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove243 v22149/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove259 v22714/EN.Certificate.ReplayGluingRows.Block088.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove272 v18983/EN.Certificate.ReplayGluingRows.Block088.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove285 v20048/EN.Certificate.ReplayGluingRows.Blo\
    ck088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove298 v23651/EN.Certificate.ReplayGluing\
    Rows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v23706/EN.Certificate.Repl\
    ayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove332 v24866/EN.Certific\
    ate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove358 v28438/EN.\
    Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove381 v2\
    8440/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve393 v31380/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove405 v27776/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove417 v29728/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove428 v33310/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove443 v33549/EN.Certificate.ReplayGluingRows.Block088.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove459"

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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template46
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template46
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template48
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template48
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template48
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template49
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template50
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template50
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template49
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template50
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template49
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template50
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
    ";;;;;;;;;;;;;;;;;;;;;;;v15997 v16159 v16361 v16595 v16361 v16595 v18262 v18689 v16816 v21\
      710 v18301 v22274 v18301 v22274 v25706 v25932;v16072 v16631 v16632 v17885 v17176 v18765 \
      v22376 v23043 v17177 v22378 v18769 v23047 v19263 v26340 v26343 v30607;v16071 v16630 v166\
      30 v17882 v17175 v18764 v22375 v23041 v17175 v22375 v18764 v23041 v19262 v26339 v26339 v\
      30605;v16067 v16619 v16625 v17875 v17167 v18739 v22359 v23013 v17174 v22367 v18756 v2303\
      2 v19260 v26318 v26328 v30588;v05457 v06315 v07584 v07771;v16901 v18447 v22161 v22728 v1\
      8965 v20037 v23651 v23700 v24859 v28444 v28454 v31385 v27760 v29703 v33309 v33533;v1690\
      9 v18449 v22164 v22732 v18974 v20060 v23660 v23721 v24860 v28447 v28451 v31388 v27761 v2\
      9736 v33319 v33566;v05426 v06266 v07604 v07850;v16898 v18440 v22154 v22719 v18978 v2005\
      8 v23656 v23718 v24857 v28443 v28443 v31383 v27758 v29735 v33316 v33564;v05463 v06322 v0\
      7614 v07811;v16910 v18451 v22162 v22729 v18981 v20050 v23658 v23708 v24862 v28446 v2845\
      5 v31386 v27764 v29727 v33318 v33550"

/-- The serialization and relabeling witnesses for row 023 from column 000. -/
noncomputable def Row023From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;v15997/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0001.maskMove203 v16159/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove234 v16361/EN.Certificate.ReplayGluingRows.Block088.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v16595/EN.Certificate.ReplayGluingRows.Block088\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v16361/EN.Certificate.ReplayGluingRows.\
    Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v16595/EN.Certificate.ReplayGlu\
    ingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v18262/EN.Certificate.R\
    eplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove307 v18689/EN.Certi\
    ficate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v16816/\
    EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove34\
    4 v21710/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove370 v18301/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove389 v22274/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove399 v18301/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove412 v22274/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove423 v25706/EN.Certificate.ReplayGluingRows.Block088.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove437 v25932/EN.Certificate.ReplayGluingRows.Block\
    088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453;v16072/EN.Certificate.ReplayGluingRo\
    ws.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove206 v16631/EN.Certificate.Replay\
    GluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove237 v16632/EN.Certificat\
    e.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v17885/EN.Ce\
    rtificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v171\
    76/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    281 v18765/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove295 v22376/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove308 v23043/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove327 v17177/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove348 v22378/EN.Certificate.ReplayGluingRows.Block088.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove374 v18769/EN.Certificate.ReplayGluingRows.Block088.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove390 v23047/EN.Certificate.ReplayGluingRows.Blo\
    ck088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove400 v19263/EN.Certificate.ReplayGluing\
    Rows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove413 v26340/EN.Certificate.Repl\
    ayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove424 v26343/EN.Certific\
    ate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove438 v30607/EN.\
    Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove454;v1\
    6071/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve204 v16630/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove235 v16630/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove254 v17882/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove268 v17175/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove281 v18764/EN.Certificate.ReplayGluingRows.Block088.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove295 v22375/EN.Certificate.ReplayGluingRows.Block088.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove308 v23041/EN.Certificate.ReplayGluingRows.B\
    lock088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove327 v17175/EN.Certificate.ReplayGlui\
    ngRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove347 v22375/EN.Certificate.Re\
    playGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove373 v18764/EN.Certif\
    icate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove390 v23041/E\
    N.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove400 \
    v19262/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move413 v26339/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove424 v26339/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove438 v30605/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove454;v16067/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove206 v16619/EN.Certificate.ReplayGluingRows.Block088.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove237 v16625/EN.Certificate.ReplayGluingRows.Block08\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v17875/EN.Certificate.ReplayGluingRows\
    .Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v17167/EN.Certificate.ReplayGl\
    uingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v18739/EN.Certificate.\
    ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 v22359/EN.Cert\
    ificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove308 v23013\
    /EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove32\
    7 v17174/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove348 v22367/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove374 v18756/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove390 v23032/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove400 v19260/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove413 v26318/EN.Certificate.ReplayGluingRows.Block088.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove424 v26328/EN.Certificate.ReplayGluingRows.Block\
    088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove438 v30588/EN.Certificate.ReplayGluingRo\
    ws.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove454;v05457/EN.Certificate.Replay\
    GluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove89 v06315/EN.Certificate\
    .ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove150 v07584/EN.Cer\
    tificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove178 v0777\
    1/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove1\
    86;v16901/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove214 v18447/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0001.maskMove243 v22161/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0002.maskMove259 v22728/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0002.maskMove272 v18965/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0002.maskMove286 v20037/EN.Certificate.ReplayGluingRows.Block088.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0002.maskMove299 v23651/EN.Certificate.ReplayGluingRows.Bloc\
    k088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove317 v23700/EN.Certificate.ReplayGluingR\
    ows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove333 v24859/EN.Certificate.Repla\
    yGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove358 v28444/EN.Certifica\
    te.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove381 v28454/EN.C\
    ertificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove393 v31\
    385/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMov\
    e405 v27760/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003\
    .maskMove417 v29703/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0003.maskMove428 v33309/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0003.maskMove444 v33533/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0003.maskMove459;v16909/EN.Certificate.ReplayGluingRows.Block088.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0001.maskMove215 v18449/EN.Certificate.ReplayGluingRows.Block088.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v22164/EN.Certificate.ReplayGluingRows.Bl\
    ock088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove259 v22732/EN.Certificate.ReplayGluin\
    gRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v18974/EN.Certificate.Rep\
    layGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove286 v20060/EN.Certifi\
    cate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove299 v23660/EN\
    .Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove315 v\
    23721/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskM\
    ove333 v24860/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    02.maskMove358 v28447/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0002.maskMove381 v28451/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0003.maskMove393 v31388/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0003.maskMove405 v27761/EN.Certificate.ReplayGluingRows.Block088.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0003.maskMove417 v29736/EN.Certificate.ReplayGluingRows.Block088\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove428 v33319/EN.Certificate.ReplayGluingRows.\
    Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove443 v33566/EN.Certificate.ReplayGlu\
    ingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove459;v05426/EN.Certificate.R\
    eplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove88 v06266/EN.Certif\
    icate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove150 v07604/E\
    N.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove176 \
    v07850/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move185;v16898/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove215 v18440/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove243 v22154/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove259 v22719/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove272 v18978/EN.Certificate.ReplayGluingRows.Block088.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove285 v20058/EN.Certificate.ReplayGluingRows.Block08\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove298 v23656/EN.Certificate.ReplayGluingRows\
    .Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v23718/EN.Certificate.ReplayGl\
    uingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove332 v24857/EN.Certificate.\
    ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove358 v28443/EN.Cert\
    ificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove381 v28443\
    /EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove39\
    3 v31383/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove405 v27758/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove417 v29735/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove428 v33316/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove443 v33564/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove459;v05463/EN.Certificate.ReplayGluingRows.Block088.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove89 v06322/EN.Certificate.ReplayGluingRows.Block0\
    88.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove150 v07614/EN.Certificate.ReplayGluingRow\
    s.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove177 v07811/EN.Certificate.ReplayG\
    luingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove185;v16910/EN.Certificate\
    .ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove215 v18451/EN.Cer\
    tificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v2216\
    2/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove2\
    59 v22729/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.m\
    askMove272 v18981/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0002.maskMove286 v20050/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0002.maskMove298 v23658/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0002.maskMove315 v23708/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0002.maskMove332 v24862/EN.Certificate.ReplayGluingRows.Block088.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0002.maskMove358 v28446/EN.Certificate.ReplayGluingRows.Bloc\
    k088.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove381 v28455/EN.Certificate.ReplayGluingR\
    ows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove393 v31386/EN.Certificate.Repla\
    yGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove405 v27764/EN.Certifica\
    te.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove417 v29727/EN.C\
    ertificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove428 v33\
    318/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMov\
    e443 v33550/EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003\
    .maskMove459"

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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template46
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template48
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template48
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template48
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template49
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template50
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template50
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template49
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template50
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template49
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
      EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.Templates.Part0001.template50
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

end EN.Certificate.ReplayGluingRows.Block088.Rows016From000
end
