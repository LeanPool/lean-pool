/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.RowLiteral
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block059.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Targets
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000


public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0000
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingTemplateBridge
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Replay.Keys.P067
public import LeanPool.ErdosNesetril.Replay.Keys.P068
public import LeanPool.ErdosNesetril.Replay.Keys.P072
public import LeanPool.ErdosNesetril.Replay.Keys.P073
public import LeanPool.ErdosNesetril.Replay.Keys.P075
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P058

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block072.Rows024From000

open EN.Certificate.ReplayGluingRows.Block072
    EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 024 starting at column 000. -/
noncomputable def Row024From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;v19950 v23796 v27957 v33420 v27957 v33420 v41126 v41908 v23800 v44815 \
    v33433 v45152 v33433 v45152 v41923 v46389;v19944 v23780 v27948 v33390 v27939 v33379 v41128 v41\
    911 v23789 v44811 v33411 v45144 v33400 v45137 v41922 v46384;v19946 v23788 v27942 v33399 v2794\
    9 v33406 v41130 v41913 v23782 v44809 v33384 v45134 v33391 v45147 v41918 v46382;v19951 v23797 v\
    27962 v33429 v27958 v33421 v41133 v41913 v23797 v44817 v33429 v45166 v33421 v45155 v41913 v463\
    91;v20488 v23966 v29991 v34040 v29387 v33945 v41200 v41940 v32881 v44895 v41238 v45421 v39481 \
    v45298 v46380 v46436;v20492 v23958 v30001 v34029 v29393 v33934 v41189 v41926 v32895 v44894 v41\
    244 v45409 v39500 v45297 v46366 v46400;v20496 v23973 v30009 v34050 v29399 v33955 v41210 v4193\
    3 v32894 v44896 v41231 v45410 v39501 v45299 v46373 v46427;v20468 v23961 v30011 v34061 v29353 v\
    33938 v41220 v41942 v32868 v44898 v41214 v45426 v39454 v45301 v46376 v46412;v20483 v23975 v300\
    04 v34062 v29380 v33957 v41222 v41948 v32860 v44900 v41193 v45428 v39464 v45303 v46371 v46439;\
    v20497 v23977 v30019 v34067 v29400 v33959 v41224 v41944 v32886 v44903 v41253 v45427 v39488 v45\
    307 v46382 v46422"

/-- The serialization and relabeling witnesses for row 024 from column 000. -/
noncomputable def Row024From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;v19950/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove190 v23796/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove218 v27957/EN.Certificate.ReplayGluingRows.Block072.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove237 v33420/EN.Certificate.ReplayGluingRows.Block07\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v27957/EN.Certificate.ReplayGluingRows\
    .Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove263 v33420/EN.Certificate.ReplayGl\
    uingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove276 v41126/EN.Certificate.\
    ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove292 v41908/EN.Cert\
    ificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove321 v23800\
    /EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove34\
    1 v44815/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove365 v33433/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove387 v45152/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove401 v33433/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove416 v45152/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove430 v41923/EN.Certificate.ReplayGluingRows.Block072.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove448 v46389/EN.Certificate.ReplayGluingRows.Block\
    072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove471;v19944/EN.Certificate.ReplayGluingRo\
    ws.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove191 v23780/EN.Certificate.Replay\
    GluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove220 v27948/EN.Certificat\
    e.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove237 v33390/EN.Ce\
    rtificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v279\
    39/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    263 v33379/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove276 v41128/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove292 v41911/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove320 v23789/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove343 v44811/EN.Certificate.ReplayGluingRows.Block072.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove369 v33411/EN.Certificate.ReplayGluingRows.Block072.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove387 v45144/EN.Certificate.ReplayGluingRows.Blo\
    ck072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove401 v33400/EN.Certificate.ReplayGluing\
    Rows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove416 v45137/EN.Certificate.Repl\
    ayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove431 v41922/EN.Certific\
    ate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove448 v46384/EN.\
    Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove470;v1\
    9946/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve194 v23788/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove219 v27942/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove238 v33399/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove252 v27949/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove264 v33406/EN.Certificate.ReplayGluingRows.Block072.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove276 v41130/EN.Certificate.ReplayGluingRows.Block072.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove292 v41913/EN.Certificate.ReplayGluingRows.B\
    lock072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 v23782/EN.Certificate.ReplayGlui\
    ngRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove342 v44809/EN.Certificate.Re\
    playGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove366 v33384/EN.Certif\
    icate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove387 v45134/E\
    N.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove401 \
    v33391/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move416 v45147/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove431 v41918/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove447 v46382/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove472;v19951/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove195 v23797/EN.Certificate.ReplayGluingRows.Block072.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove220 v27962/EN.Certificate.ReplayGluingRows.Block07\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove238 v33429/EN.Certificate.ReplayGluingRows\
    .Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v27958/EN.Certificate.ReplayGl\
    uingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove264 v33421/EN.Certificate.\
    ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove276 v41133/EN.Cert\
    ificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove292 v41913\
    /EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove32\
    0 v23797/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove343 v44817/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove367 v33429/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove387 v45166/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove401 v33421/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove416 v45155/EN.Certificate.ReplayGluingRows.Block072.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove431 v41913/EN.Certificate.ReplayGluingRows.Block\
    072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove450 v46391/EN.Certificate.ReplayGluingRo\
    ws.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove470;v20488/EN.Certificate.Replay\
    GluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove200 v23966/EN.Certificat\
    e.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove224 v29991/EN.Ce\
    rtificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v340\
    40/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    255 v29387/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove268 v33945/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove279 v41200/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove302 v41940/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove324 v32881/EN.Certificate.ReplayGluingRows.Block072.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove347 v44895/EN.Certificate.ReplayGluingRows.Block072.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove373 v41238/EN.Certificate.ReplayGluingRows.Blo\
    ck072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove391 v45421/EN.Certificate.ReplayGluing\
    Rows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove406 v39481/EN.Certificate.Repl\
    ayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove420 v45298/EN.Certific\
    ate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove434 v46380/EN.\
    Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove454 v4\
    6436/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve475;v20492/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove200 v23958/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove224 v30001/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove242 v34029/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove255 v29393/EN.Certificate.ReplayGluingRows.Block072.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v33934/EN.Certificate.ReplayGluingRows.Block072.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove279 v41189/EN.Certificate.ReplayGluingRows.B\
    lock072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove302 v41926/EN.Certificate.ReplayGlui\
    ngRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v32895/EN.Certificate.Re\
    playGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove347 v44894/EN.Certif\
    icate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove373 v41244/E\
    N.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove391 \
    v45409/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move407 v39500/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove420 v45297/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove434 v46366/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove454 v46400/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove475;v20496/EN.Certificate.ReplayGluingRows.Block072.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove200 v23973/EN.Certificate.ReplayGluingRows.Block07\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove224 v30009/EN.Certificate.ReplayGluingRows\
    .Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v34050/EN.Certificate.ReplayGl\
    uingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v29399/EN.Certificate.\
    ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v33955/EN.Cert\
    ificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove279 v41210\
    /EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove30\
    2 v41933/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove325 v32894/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove347 v44896/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove373 v41231/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove391 v45410/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove406 v39501/EN.Certificate.ReplayGluingRows.Block072.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove420 v45299/EN.Certificate.ReplayGluingRows.Block\
    072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove434 v46373/EN.Certificate.ReplayGluingRo\
    ws.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove454 v46427/EN.Certificate.Replay\
    GluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove475;v20468/EN.Certificat\
    e.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove200 v23961/EN.Ce\
    rtificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v300\
    11/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    243 v34061/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove255 v29353/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove268 v33938/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove280 v41220/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove302 v41942/EN.Certificate.ReplayGluingRows.Block072.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove325 v32868/EN.Certificate.ReplayGluingRows.Block072.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove347 v44898/EN.Certificate.ReplayGluingRows.Blo\
    ck072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove373 v41214/EN.Certificate.ReplayGluing\
    Rows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove391 v45426/EN.Certificate.Repl\
    ayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove407 v39454/EN.Certific\
    ate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove420 v45301/EN.\
    Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove434 v4\
    6376/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve455 v46412/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove475;v20483/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove201 v23975/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove227 v30004/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove243 v34062/EN.Certificate.ReplayGluingRows.Block072.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v29380/EN.Certificate.ReplayGluingRows.Block072.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v33957/EN.Certificate.ReplayGluingRows.B\
    lock072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove279 v41222/EN.Certificate.ReplayGlui\
    ngRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove302 v41948/EN.Certificate.Re\
    playGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v32860/EN.Certif\
    icate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove348 v44900/E\
    N.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove376 \
    v41193/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move391 v45428/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove407 v39464/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove420 v45303/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove434 v46371/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove456 v46439/EN.Certificate.ReplayGluingRows.Block072.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove475;v20497/EN.Certificate.ReplayGluingRows.Block07\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove200 v23977/EN.Certificate.ReplayGluingRows\
    .Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove224 v30019/EN.Certificate.ReplayGl\
    uingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v34067/EN.Certificate.\
    ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v29400/EN.Cert\
    ificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v33959\
    /EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove27\
    9 v41224/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove302 v41944/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove325 v32886/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove347 v44903/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove373 v41253/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove391 v45427/EN.Certificate.ReplayGluingRows.Block072.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove407 v39488/EN.Certificate.ReplayGluingRows.Block\
    072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove420 v45307/EN.Certificate.ReplayGluingRo\
    ws.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove434 v46382/EN.Certificate.Replay\
    GluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove454 v46422/EN.Certificat\
    e.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove475"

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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
    ";;;;;;;;;;;;;;;;;;;;;;;;;v19941 v23777 v27936 v33375 v27936 v33375 v41136 v41915 v23785 v4480\
    6 v33396 v45131 v33396 v45131 v41920 v46381;v19942 v23778 v27935 v33376 v27945 v33387 v41138 v\
    41917 v23778 v44805 v33376 v45129 v33387 v45141 v41917 v46387;v19946 v23782 v27942 v33384 v279\
    49 v33391 v41130 v41918 v23788 v44809 v33399 v45134 v33406 v45147 v41913 v46382;v20473 v23967 \
    v29992 v34041 v29370 v33947 v41202 v41945 v32872 v44914 v41202 v45423 v39470 v45322 v46390 v46\
    438;v20474 v23960 v29994 v34030 v29371 v33937 v41191 v41929 v32876 v44908 v41203 v45412 v3947\
    4 v45313 v46368 v46403;v20475 v23968 v29993 v34051 v29373 v33949 v41212 v41936 v32875 v44899 v\
    41201 v45412 v39475 v45323 v46377 v46430;v20464 v23957 v29990 v34069 v29349 v33933 v41229 v419\
    54 v32864 v44906 v41199 v45441 v39450 v45310 v46374 v46415;v20472 v23966 v29989 v34070 v29369 \
    v33946 v41237 v41967 v32855 v44895 v41187 v45432 v39460 v45321 v46367 v46440;v20476 v23969 v29\
    997 v34075 v29374 v33950 v41239 v41961 v32873 v44916 v41208 v45443 v39471 v45326 v46391 v46422"

/-- The serialization and relabeling witnesses for row 025 from column 000. -/
noncomputable def Row025From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;v19941/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove190 v23777/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove218 v27936/EN.Certificate.ReplayGluingRows.Block072.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove237 v33375/EN.Certificate.ReplayGluingRows.Block0\
    72.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v27936/EN.Certificate.ReplayGluingRow\
    s.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove263 v33375/EN.Certificate.ReplayG\
    luingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove276 v41136/EN.Certificate\
    .ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove292 v41915/EN.Cer\
    tificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove317 v2378\
    5/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove3\
    41 v44806/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.m\
    askMove368 v33396/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0003.maskMove387 v45131/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0003.maskMove402 v33396/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0003.maskMove416 v45131/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0003.maskMove431 v41920/EN.Certificate.ReplayGluingRows.Block072.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0003.maskMove446 v46381/EN.Certificate.ReplayGluingRows.Bloc\
    k072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove469;v19942/EN.Certificate.ReplayGluingR\
    ows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove194 v23778/EN.Certificate.Repla\
    yGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove219 v27935/EN.Certifica\
    te.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove238 v33376/EN.C\
    ertificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v27\
    945/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMov\
    e264 v33387/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002\
    .maskMove276 v41138/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0002.maskMove292 v41917/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0002.maskMove316 v23778/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0002.maskMove342 v44805/EN.Certificate.ReplayGluingRows.Block072.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0002.maskMove366 v33376/EN.Certificate.ReplayGluingRows.Block072.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove387 v45129/EN.Certificate.ReplayGluingRows.Bl\
    ock072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove401 v33387/EN.Certificate.ReplayGluin\
    gRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove416 v45141/EN.Certificate.Rep\
    layGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove431 v41917/EN.Certifi\
    cate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove447 v46387/EN\
    .Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove469;v\
    19946/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
    ove190 v23782/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove218 v27942/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0001.maskMove237 v33384/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0001.maskMove252 v27949/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0002.maskMove263 v33391/EN.Certificate.ReplayGluingRows.Block072.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0002.maskMove276 v41130/EN.Certificate.ReplayGluingRows.Block072\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 v41918/EN.Certificate.ReplayGluingRows.\
    Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove316 v23788/EN.Certificate.ReplayGlu\
    ingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove341 v44809/EN.Certificate.R\
    eplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove368 v33399/EN.Certi\
    ficate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove387 v45134/\
    EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove40\
    2 v33406/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove416 v45147/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove430 v41913/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove449 v46382/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove469;v20473/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove200 v23967/EN.Certificate.ReplayGluingRows.Block072.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v29992/EN.Certificate.ReplayGluingRows.Block\
    072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v34041/EN.Certificate.ReplayGluingRo\
    ws.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v29370/EN.Certificate.Replay\
    GluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v33947/EN.Certificat\
    e.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v41202/EN.Ce\
    rtificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove302 v419\
    45/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    324 v32872/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove347 v44914/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove375 v41202/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove391 v45423/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove406 v39470/EN.Certificate.ReplayGluingRows.Block072.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove420 v45322/EN.Certificate.ReplayGluingRows.Block072.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove435 v46390/EN.Certificate.ReplayGluingRows.Blo\
    ck072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove454 v46438/EN.Certificate.ReplayGluing\
    Rows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove476;v20474/EN.Certificate.Repl\
    ayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove200 v23960/EN.Certific\
    ate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove224 v29994/EN.\
    Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v3\
    4030/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve255 v29371/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove268 v33937/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove279 v41191/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove302 v41929/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove324 v32876/EN.Certificate.ReplayGluingRows.Block072.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove347 v44908/EN.Certificate.ReplayGluingRows.Block072.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove373 v41203/EN.Certificate.ReplayGluingRows.B\
    lock072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove391 v45412/EN.Certificate.ReplayGlui\
    ngRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove407 v39474/EN.Certificate.Re\
    playGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove420 v45313/EN.Certif\
    icate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove434 v46368/E\
    N.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove454 \
    v46403/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move475;v20475/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove201 v23968/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove227 v29993/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove243 v34051/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove255 v29373/EN.Certificate.ReplayGluingRows.Block072.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v33949/EN.Certificate.ReplayGluingRows.Block07\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v41212/EN.Certificate.ReplayGluingRows\
    .Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove302 v41936/EN.Certificate.ReplayGl\
    uingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove324 v32875/EN.Certificate.\
    ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove348 v44899/EN.Cert\
    ificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove374 v41201\
    /EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove39\
    1 v45412/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove406 v39475/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove420 v45323/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove435 v46377/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove457 v46430/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove475;v20464/EN.Certificate.ReplayGluingRows.Block072.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove200 v23957/EN.Certificate.ReplayGluingRows.Block\
    072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v29990/EN.Certificate.ReplayGluingRo\
    ws.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v34069/EN.Certificate.Replay\
    GluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v29349/EN.Certificat\
    e.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v33933/EN.Ce\
    rtificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v412\
    29/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    302 v41954/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove324 v32864/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove347 v44906/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove375 v41199/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove391 v45441/EN.Certificate.ReplayGluingRows.Block072.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove406 v39450/EN.Certificate.ReplayGluingRows.Block072.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove420 v45310/EN.Certificate.ReplayGluingRows.Blo\
    ck072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove435 v46374/EN.Certificate.ReplayGluing\
    Rows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove456 v46415/EN.Certificate.Repl\
    ayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove475;v20472/EN.Certific\
    ate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove201 v23966/EN.\
    Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove227 v2\
    9989/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve243 v34070/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove255 v29369/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove268 v33946/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove280 v41237/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove302 v41967/EN.Certificate.ReplayGluingRows.Block072.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove324 v32855/EN.Certificate.ReplayGluingRows.Block072.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove348 v44895/EN.Certificate.ReplayGluingRows.B\
    lock072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove376 v41187/EN.Certificate.ReplayGlui\
    ngRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove391 v45432/EN.Certificate.Re\
    playGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove406 v39460/EN.Certif\
    icate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove420 v45321/E\
    N.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove435 \
    v46367/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move456 v46440/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove476;v20476/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove200 v23969/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove226 v29997/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove243 v34075/EN.Certificate.ReplayGluingRows.Block072.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v29374/EN.Certificate.ReplayGluingRows.Block07\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v33950/EN.Certificate.ReplayGluingRows\
    .Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v41239/EN.Certificate.ReplayGl\
    uingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove302 v41961/EN.Certificate.\
    ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove324 v32873/EN.Cert\
    ificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove347 v44916\
    /EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove37\
    5 v41208/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove391 v45443/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove407 v39471/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove420 v45326/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove435 v46391/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove455 v46422/EN.Certificate.ReplayGluingRows.Block072.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove476"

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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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

end EN.Certificate.ReplayGluingRows.Block072.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block072.Rows024From000

open EN.Certificate.ReplayGluingRows.Block072
    EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 026 starting at column 000. -/
noncomputable def Row026From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v19941 v23785 v27936 v33396 v27936 v33396 v41136 v41920 v23777 v4480\
    6 v33375 v45131 v33375 v45131 v41915 v46381;v19944 v23789 v27948 v33411 v27939 v33400 v41128 v\
    41922 v23780 v44811 v33390 v45144 v33379 v45137 v41911 v46384;v20480 v23968 v29995 v34044 v293\
    61 v33948 v41204 v41947 v32856 v44899 v41221 v45425 v39440 v45302 v46383 v46446;v20481 v23961 \
    v30004 v34033 v29362 v33938 v41193 v41931 v32861 v44898 v41222 v45418 v39444 v45301 v46371 v46\
    407;v20483 v23975 v30011 v34054 v29364 v33957 v41214 v41938 v32860 v44900 v41220 v45414 v3944\
    5 v45303 v46376 v46434;v20465 v23958 v30009 v34078 v29348 v33934 v41231 v41956 v32854 v44894 v\
    41210 v45445 v39437 v45297 v46373 v46419;v20479 v23973 v30001 v34084 v29360 v33955 v41244 v419\
    70 v32853 v44896 v41189 v45434 v39438 v45299 v46366 v46449;v20484 v23976 v30018 v34093 v29365 \
    v33958 v41250 v41963 v32857 v44902 v41227 v45453 v39441 v45306 v46384 v46425"

/-- The serialization and relabeling witnesses for row 026 from column 000. -/
noncomputable def Row026From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v19941/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove193 v23785/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove218 v27936/EN.Certificate.ReplayGluingRows.Block072.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove238 v33396/EN.Certificate.ReplayGluingRows.Block\
    072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v27936/EN.Certificate.ReplayGluingRo\
    ws.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove264 v33396/EN.Certificate.Replay\
    GluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove276 v41136/EN.Certificat\
    e.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v41920/EN.Ce\
    rtificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove317 v237\
    77/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    341 v44806/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove365 v33375/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove387 v45131/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove401 v33375/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove416 v45131/EN.Certificate.ReplayGluingRows.Block072.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove430 v41915/EN.Certificate.ReplayGluingRows.Block072.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove446 v46381/EN.Certificate.ReplayGluingRows.Blo\
    ck072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove471;v19944/EN.Certificate.ReplayGluing\
    Rows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove195 v23789/EN.Certificate.Repl\
    ayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove220 v27948/EN.Certific\
    ate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove238 v33411/EN.\
    Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v2\
    7939/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve264 v33400/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove276 v41128/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove295 v41922/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove319 v23780/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove343 v44811/EN.Certificate.ReplayGluingRows.Block072.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove367 v33390/EN.Certificate.ReplayGluingRows.Block072.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove387 v45144/EN.Certificate.ReplayGluingRows.B\
    lock072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove402 v33379/EN.Certificate.ReplayGlui\
    ngRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove416 v45137/EN.Certificate.Re\
    playGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove430 v41911/EN.Certif\
    icate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove449 v46384/E\
    N.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove471;\
    v20480/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move200 v23968/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove224 v29995/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove242 v34044/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove255 v29361/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove268 v33948/EN.Certificate.ReplayGluingRows.Block072.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove279 v41204/EN.Certificate.ReplayGluingRows.Block07\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove302 v41947/EN.Certificate.ReplayGluingRows\
    .Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove324 v32856/EN.Certificate.ReplayGl\
    uingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove347 v44899/EN.Certificate.\
    ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove375 v41221/EN.Cert\
    ificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove391 v45425\
    /EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove40\
    6 v39440/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove420 v45302/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove435 v46383/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove456 v46446/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove475;v20481/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove200 v23961/EN.Certificate.ReplayGluingRows.Block072.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove224 v30004/EN.Certificate.ReplayGluingRows.Block\
    072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v34033/EN.Certificate.ReplayGluingRo\
    ws.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v29362/EN.Certificate.Replay\
    GluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v33938/EN.Certificat\
    e.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove279 v41193/EN.Ce\
    rtificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove302 v419\
    31/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    324 v32861/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove347 v44898/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove375 v41222/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove391 v45418/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove407 v39444/EN.Certificate.ReplayGluingRows.Block072.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove420 v45301/EN.Certificate.ReplayGluingRows.Block072.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove435 v46371/EN.Certificate.ReplayGluingRows.Blo\
    ck072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove454 v46407/EN.Certificate.ReplayGluing\
    Rows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove475;v20483/EN.Certificate.Repl\
    ayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove200 v23975/EN.Certific\
    ate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v30011/EN.\
    Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v3\
    4054/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve255 v29364/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove268 v33957/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove280 v41214/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove302 v41938/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove324 v32860/EN.Certificate.ReplayGluingRows.Block072.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove347 v44900/EN.Certificate.ReplayGluingRows.Block072.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove375 v41220/EN.Certificate.ReplayGluingRows.B\
    lock072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove391 v45414/EN.Certificate.ReplayGlui\
    ngRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove406 v39445/EN.Certificate.Re\
    playGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove420 v45303/EN.Certif\
    icate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove435 v46376/E\
    N.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove457 \
    v46434/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move475;v20465/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove200 v23958/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove226 v30009/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove243 v34078/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove255 v29348/EN.Certificate.ReplayGluingRows.Block072.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v33934/EN.Certificate.ReplayGluingRows.Block07\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v41231/EN.Certificate.ReplayGluingRows\
    .Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove302 v41956/EN.Certificate.ReplayGl\
    uingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove324 v32854/EN.Certificate.\
    ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove347 v44894/EN.Cert\
    ificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove375 v41210\
    /EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove39\
    1 v45445/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove406 v39437/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove420 v45297/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove435 v46373/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove456 v46419/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove475;v20479/EN.Certificate.ReplayGluingRows.Block072.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove200 v23973/EN.Certificate.ReplayGluingRows.Block\
    072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v30001/EN.Certificate.ReplayGluingRo\
    ws.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v34084/EN.Certificate.Replay\
    GluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v29360/EN.Certificat\
    e.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v33955/EN.Ce\
    rtificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v412\
    44/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    302 v41970/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove324 v32853/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove347 v44896/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove375 v41189/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove391 v45434/EN.Certificate.ReplayGluingRows.Block072.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove406 v39438/EN.Certificate.ReplayGluingRows.Block072.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove420 v45299/EN.Certificate.ReplayGluingRows.Blo\
    ck072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove435 v46366/EN.Certificate.ReplayGluing\
    Rows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove456 v46449/EN.Certificate.Repl\
    ayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove475;v20484/EN.Certific\
    ate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove200 v23976/EN.\
    Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v3\
    0018/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve243 v34093/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove255 v29365/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove268 v33958/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove280 v41250/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove302 v41963/EN.Certificate.ReplayGluingRows.Block072.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove324 v32857/EN.Certificate.ReplayGluingRows.Block072.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove347 v44902/EN.Certificate.ReplayGluingRows.B\
    lock072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove375 v41227/EN.Certificate.ReplayGlui\
    ngRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove391 v45453/EN.Certificate.Re\
    playGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove406 v39441/EN.Certif\
    icate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove420 v45306/E\
    N.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove435 \
    v46384/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move456 v46425/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove475"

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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v19950 v23800 v27957 v33433 v27957 v33433 v41126 v41923 v23796 v448\
    15 v33420 v45152 v33420 v45152 v41908 v46389;v20490 v23971 v29996 v34046 v29390 v33953 v41207 \
    v41949 v32880 v44918 v41241 v45429 v39480 v45328 v46392 v46443;v20494 v23964 v30005 v34035 v29\
    396 v33943 v41196 v41931 v32891 v44912 v41247 v45414 v39495 v45319 v46369 v46404;v20498 v2397\
    8 v30012 v34056 v29405 v33967 v41217 v41938 v32890 v44904 v41234 v45418 v39496 v45335 v46378 v\
    46431;v20470 v23964 v30012 v34080 v29356 v33943 v41234 v41958 v32867 v44912 v41217 v45448 v394\
    53 v45319 v46378 v46416;v20485 v23978 v30005 v34086 v29383 v33967 v41247 v41972 v32858 v44904 \
    v41196 v45438 v39463 v45335 v46369 v46445;v20500 v23981 v30021 v34100 v29408 v33971 v41256 v41\
    965 v32885 v44924 v41262 v45451 v39487 v45345 v46392 v46423"

/-- The serialization and relabeling witnesses for row 027 from column 000. -/
noncomputable def Row027From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v19950/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0001.maskMove193 v23800/EN.Certificate.ReplayGluingRows.Block072.\
      SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove218 v27957/EN.Certificate.ReplayGluing\
      Rows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove238 v33433/EN.Certificat\
      e.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v27957\
      /EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
      Move264 v33433/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0002.maskMove276 v41126/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0002.maskMove294 v41923/EN.Certificate.ReplayGluingRows.Block072.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove319 v23796/EN.Certificate.ReplayGluingRows\
      .Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove341 v44815/EN.Certificate.Re\
      playGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove368 v33420/EN.\
      Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
      387 v45152/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0003.maskMove402 v33420/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0003.maskMove416 v45152/EN.Certificate.ReplayGluingRows.Block072.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0003.maskMove431 v41908/EN.Certificate.ReplayGluingRows.Blo\
      ck072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove450 v46389/EN.Certificate.Replay\
      GluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove469;v20490/EN.Cert\
      ificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove200 \
      v23971/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      1.maskMove224 v29996/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Mas\
      kMoves.Part0001.maskMove242 v34046/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0001.maskMove255 v29390/EN.Certificate.ReplayGluingRows.Block07\
      2.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v33953/EN.Certificate.ReplayGlui\
      ngRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove279 v41207/EN.Certific\
      ate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove302 v419\
      49/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
      skMove324 v32880/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMov\
      es.Part0002.maskMove347 v44918/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0002.maskMove373 v41241/EN.Certificate.ReplayGluingRows.Block072.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove391 v45429/EN.Certificate.ReplayGluingRo\
      ws.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove406 v39480/EN.Certificate.\
      ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove420 v45328/E\
      N.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
      ve434 v46392/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.P\
      art0003.maskMove454 v46443/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1\
      b7.MaskMoves.Part0003.maskMove475;v20494/EN.Certificate.ReplayGluingRows.Block072.Shared\
      Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove200 v23964/EN.Certificate.ReplayGluingRows.B\
      lock072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove224 v30005/EN.Certificate.Repl\
      ayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v34035/EN.Ce\
      rtificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove25\
      5 v29396/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      002.maskMove268 v33943/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.M\
      askMoves.Part0002.maskMove279 v41196/EN.Certificate.ReplayGluingRows.Block072.SharedRows\
      b657caa4c1b7.MaskMoves.Part0002.maskMove302 v41931/EN.Certificate.ReplayGluingRows.Block\
      072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v32891/EN.Certificate.ReplayGl\
      uingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove347 v44912/EN.Certif\
      icate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove373 v4\
      1247/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
      maskMove391 v45414/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskM\
      oves.Part0003.maskMove407 v39495/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0003.maskMove420 v45319/EN.Certificate.ReplayGluingRows.Block072.\
      SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove434 v46369/EN.Certificate.ReplayGluing\
      Rows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove454 v46404/EN.Certificat\
      e.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove475;v20498\
      /EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
      Move201 v23978/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0001.maskMove225 v30012/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0001.maskMove242 v34056/EN.Certificate.ReplayGluingRows.Block072.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v29405/EN.Certificate.ReplayGluingRows\
      .Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v33967/EN.Certificate.Re\
      playGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove279 v41217/EN.\
      Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
      302 v41938/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0002.maskMove325 v32890/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0002.maskMove348 v44904/EN.Certificate.ReplayGluingRows.Block072.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0002.maskMove374 v41234/EN.Certificate.ReplayGluingRows.Blo\
      ck072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove391 v45418/EN.Certificate.Replay\
      GluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove406 v39496/EN.Cert\
      ificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove420 \
      v45335/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      3.maskMove434 v46378/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Mas\
      kMoves.Part0003.maskMove454 v46431/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0003.maskMove475;v20470/EN.Certificate.ReplayGluingRows.Block07\
      2.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove200 v23964/EN.Certificate.ReplayGlui\
      ngRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v30012/EN.Certific\
      ate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v340\
      80/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
      skMove255 v29356/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMov\
      es.Part0002.maskMove268 v33943/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0002.maskMove280 v41234/EN.Certificate.ReplayGluingRows.Block072.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove302 v41958/EN.Certificate.ReplayGluingRo\
      ws.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove324 v32867/EN.Certificate.\
      ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove347 v44912/E\
      N.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
      ve375 v41217/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.P\
      art0003.maskMove391 v45448/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1\
      b7.MaskMoves.Part0003.maskMove406 v39453/EN.Certificate.ReplayGluingRows.Block072.Shared\
      Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove420 v45319/EN.Certificate.ReplayGluingRows.B\
      lock072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove435 v46378/EN.Certificate.Repl\
      ayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove455 v46416/EN.Ce\
      rtificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove47\
      5;v20485/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      001.maskMove201 v23978/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.M\
      askMoves.Part0001.maskMove227 v30005/EN.Certificate.ReplayGluingRows.Block072.SharedRows\
      b657caa4c1b7.MaskMoves.Part0001.maskMove243 v34086/EN.Certificate.ReplayGluingRows.Block\
      072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v29383/EN.Certificate.ReplayGl\
      uingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v33967/EN.Certif\
      icate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v4\
      1247/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
      maskMove302 v41972/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskM\
      oves.Part0002.maskMove324 v32858/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0002.maskMove348 v44904/EN.Certificate.ReplayGluingRows.Block072.\
      SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove376 v41196/EN.Certificate.ReplayGluing\
      Rows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove391 v45438/EN.Certificat\
      e.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove406 v39463\
      /EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
      Move420 v45335/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0003.maskMove435 v46369/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0003.maskMove456 v46445/EN.Certificate.ReplayGluingRows.Block072.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove476;v20500/EN.Certificate.ReplayGluingRows\
      .Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove200 v23981/EN.Certificate.Re\
      playGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v30021/EN.\
      Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
      243 v34100/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0001.maskMove255 v29408/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0002.maskMove268 v33971/EN.Certificate.ReplayGluingRows.Block072.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v41256/EN.Certificate.ReplayGluingRows.Blo\
      ck072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove302 v41965/EN.Certificate.Replay\
      GluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove324 v32885/EN.Cert\
      ificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove347 \
      v44924/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      2.maskMove375 v41262/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Mas\
      kMoves.Part0003.maskMove391 v45451/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0003.maskMove407 v39487/EN.Certificate.ReplayGluingRows.Block07\
      2.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove420 v45345/EN.Certificate.ReplayGlui\
      ngRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove435 v46392/EN.Certific\
      ate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove455 v464\
      23/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
      skMove476"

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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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

end EN.Certificate.ReplayGluingRows.Block072.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block072.Rows024From000

open EN.Certificate.ReplayGluingRows.Block072
    EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 028 starting at column 000. -/
noncomputable def Row028From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v20690 v24026 v30079 v34220 v30079 v34220 v41368 v42001 v35498 v44\
    986 v41650 v45506 v41650 v45506 v46420 v46594;v20691 v24018 v30080 v34209 v30068 v34197 v4135\
    7 v41979 v35500 v44978 v41652 v45473 v41651 v45460 v46398 v46578;v20692 v24027 v30081 v34221 v\
    30082 v34222 v41369 v41991 v35499 v44968 v41638 v45485 v41653 v45496 v46410 v46585;v20693 v240\
    28 v30084 v34224 v30083 v34223 v41370 v42003 v35502 v44988 v41656 v45511 v41655 v45508 v46421 \
    v46588;v20694 v24029 v30085 v34225 v30086 v34226 v41371 v42006 v35501 v44987 v41654 v45513 v41\
    657 v45514 v46424 v46596;v20695 v24031 v30089 v34230 v30087 v34228 v41372 v42005 v35503 v4499\
    1 v41661 v45512 v41660 v45510 v46423 v46595"

/-- The serialization and relabeling witnesses for row 028 from column 000. -/
noncomputable def Row028From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v20690/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove202 v24026/EN.Certificate.ReplayGluingRows.Block072.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove228 v30079/EN.Certificate.ReplayGluingRows.Block072.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove244 v34220/EN.Certificate.ReplayGluingRows.Blo\
    ck072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 v30079/EN.Certificate.ReplayGluing\
    Rows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v34220/EN.Certificate.Repl\
    ayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v41368/EN.Certific\
    ate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove304 v42001/EN.\
    Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove327 v3\
    5498/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve349 v44986/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove377 v41650/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove392 v45506/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove408 v41650/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove421 v45506/EN.Certificate.ReplayGluingRows.Block072.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove436 v46420/EN.Certificate.ReplayGluingRows.Block072.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove459 v46594/EN.Certificate.ReplayGluingRows.B\
    lock072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove478;v20691/EN.Certificate.ReplayGlui\
    ngRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove204 v24018/EN.Certificate.Re\
    playGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove230 v30080/EN.Certif\
    icate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove244 v34209/E\
    N.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 \
    v30068/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move269 v34197/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove281 v41357/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove304 v41979/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove327 v35500/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove351 v44978/EN.Certificate.ReplayGluingRows.Block072.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove379 v41652/EN.Certificate.ReplayGluingRows.Block07\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove392 v45473/EN.Certificate.ReplayGluingRows\
    .Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove408 v41651/EN.Certificate.ReplayGl\
    uingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove421 v45460/EN.Certificate.\
    ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove436 v46398/EN.Cert\
    ificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove459 v46578\
    /EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove47\
    8;v20692/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove203 v24027/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove229 v30081/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove244 v34221/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove256 v30082/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove269 v34222/EN.Certificate.ReplayGluingRows.Block072.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v41369/EN.Certificate.ReplayGluingRows.Block\
    072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove304 v41991/EN.Certificate.ReplayGluingRo\
    ws.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove327 v35499/EN.Certificate.Replay\
    GluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove350 v44968/EN.Certificat\
    e.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove378 v41638/EN.Ce\
    rtificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove392 v454\
    85/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    408 v41653/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove421 v45496/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove436 v46410/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove459 v46585/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove478;v20693/EN.Certificate.ReplayGluingRows.Block072.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove204 v24028/EN.Certificate.ReplayGluingRows.Block072.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove230 v30084/EN.Certificate.ReplayGluingRows.Blo\
    ck072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove244 v34224/EN.Certificate.ReplayGluing\
    Rows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 v30083/EN.Certificate.Repl\
    ayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v34223/EN.Certific\
    ate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v41370/EN.\
    Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove304 v4\
    2003/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve327 v35502/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove351 v44988/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove379 v41656/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove392 v45511/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove408 v41655/EN.Certificate.ReplayGluingRows.Block072.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove421 v45508/EN.Certificate.ReplayGluingRows.Block072.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove436 v46421/EN.Certificate.ReplayGluingRows.B\
    lock072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove459 v46588/EN.Certificate.ReplayGlui\
    ngRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove480;v20694/EN.Certificate.Re\
    playGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove203 v24029/EN.Certif\
    icate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v30085/E\
    N.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove244 \
    v34225/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move256 v30086/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove269 v34226/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove281 v41371/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove304 v42006/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove327 v35501/EN.Certificate.ReplayGluingRows.Block072.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove350 v44987/EN.Certificate.ReplayGluingRows.Block07\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove378 v41654/EN.Certificate.ReplayGluingRows\
    .Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove392 v45513/EN.Certificate.ReplayGl\
    uingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove408 v41657/EN.Certificate.\
    ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove421 v45514/EN.Cert\
    ificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove436 v46424\
    /EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove45\
    9 v46596/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove478;v20695/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove204 v24031/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove230 v30089/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove244 v34230/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove256 v30087/EN.Certificate.ReplayGluingRows.Block072.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v34228/EN.Certificate.ReplayGluingRows.Block\
    072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v41372/EN.Certificate.ReplayGluingRo\
    ws.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove304 v42005/EN.Certificate.Replay\
    GluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove327 v35503/EN.Certificat\
    e.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove351 v44991/EN.Ce\
    rtificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove379 v416\
    61/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    392 v45512/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove408 v41660/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove421 v45510/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove436 v46423/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove459 v46595/EN.Certificate.ReplayGluingRows.Block072.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove480"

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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v20697 v24017 v30069 v34196 v30069 v34196 v41356 v41976 v35514 v4\
    4977 v41663 v45457 v41663 v45457 v46395 v46575;v20698 v24019 v30070 v34198 v30092 v34211 v4135\
    9 v41978 v35507 v44967 v41639 v45458 v41674 v45472 v46397 v46577;v20700 v24021 v30073 v34201 v\
    30093 v34212 v41361 v41984 v35517 v44981 v41667 v45465 v41676 v45475 v46402 v46579;v20701 v240\
    22 v30074 v34202 v30096 v34215 v41363 v41988 v35515 v44979 v41665 v45467 v41678 v45481 v46406 \
    v46582;v20703 v24025 v30078 v34207 v30097 v34217 v41366 v41986 v35519 v44985 v41672 v45466 v41\
    681 v45477 v46404 v46580"

/-- The serialization and relabeling witnesses for row 029 from column 000. -/
noncomputable def Row029From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v20697/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove202 v24017/EN.Certificate.ReplayGluingRows.Block072.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0001.maskMove228 v30069/EN.Certificate.ReplayGluingRows.Block072.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove244 v34196/EN.Certificate.ReplayGluingRows.Bl\
    ock072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 v30069/EN.Certificate.ReplayGluin\
    gRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v34196/EN.Certificate.Rep\
    layGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v41356/EN.Certifi\
    cate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove304 v41976/EN\
    .Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove327 v\
    35514/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskM\
    ove349 v44977/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    02.maskMove377 v41663/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0003.maskMove392 v45457/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0003.maskMove408 v41663/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0003.maskMove421 v45457/EN.Certificate.ReplayGluingRows.Block072.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0003.maskMove436 v46395/EN.Certificate.ReplayGluingRows.Block072\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove459 v46575/EN.Certificate.ReplayGluingRows.\
    Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove478;v20698/EN.Certificate.ReplayGlu\
    ingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove203 v24019/EN.Certificate.R\
    eplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v30070/EN.Certi\
    ficate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove244 v34198/\
    EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove25\
    6 v30092/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove269 v34211/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove281 v41359/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove303 v41978/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove326 v35507/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove350 v44967/EN.Certificate.ReplayGluingRows.Block072.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove378 v41639/EN.Certificate.ReplayGluingRows.Block\
    072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove392 v45458/EN.Certificate.ReplayGluingRo\
    ws.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove408 v41674/EN.Certificate.Replay\
    GluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove421 v45472/EN.Certificat\
    e.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove436 v46397/EN.Ce\
    rtificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove458 v465\
    77/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    477;v20700/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove202 v24021/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove228 v30073/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove244 v34201/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove256 v30093/EN.Certificate.ReplayGluingRows.Block072.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove269 v34212/EN.Certificate.ReplayGluingRows.Block072.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v41361/EN.Certificate.ReplayGluingRows.Blo\
    ck072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove303 v41984/EN.Certificate.ReplayGluing\
    Rows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v35517/EN.Certificate.Repl\
    ayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove349 v44981/EN.Certific\
    ate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove377 v41667/EN.\
    Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove392 v4\
    5465/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve408 v41676/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove421 v45475/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove436 v46402/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove458 v46579/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove477;v20701/EN.Certificate.ReplayGluingRows.Block072.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove203 v24022/EN.Certificate.ReplayGluingRows.Block072.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v30074/EN.Certificate.ReplayGluingRows.B\
    lock072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove244 v34202/EN.Certificate.ReplayGlui\
    ngRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 v30096/EN.Certificate.Re\
    playGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v34215/EN.Certif\
    icate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v41363/E\
    N.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove303 \
    v41988/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move326 v35515/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove350 v44979/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove378 v41665/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove392 v45467/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove408 v41678/EN.Certificate.ReplayGluingRows.Block072.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove421 v45481/EN.Certificate.ReplayGluingRows.Block07\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove436 v46406/EN.Certificate.ReplayGluingRows\
    .Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove458 v46582/EN.Certificate.ReplayGl\
    uingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove477;v20703/EN.Certificate.\
    ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove202 v24025/EN.Cert\
    ificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove228 v30078\
    /EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove24\
    4 v34207/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove256 v30097/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove269 v34217/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove281 v41366/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove303 v41986/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove326 v35519/EN.Certificate.ReplayGluingRows.Block072.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove349 v44985/EN.Certificate.ReplayGluingRows.Block\
    072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove377 v41672/EN.Certificate.ReplayGluingRo\
    ws.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove392 v45466/EN.Certificate.Replay\
    GluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove408 v41681/EN.Certificat\
    e.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove421 v45477/EN.Ce\
    rtificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove436 v464\
    04/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    458 v46580/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove477"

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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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

end EN.Certificate.ReplayGluingRows.Block072.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block072.Rows024From000

open EN.Certificate.ReplayGluingRows.Block072
    EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 030 starting at column 000. -/
noncomputable def Row030From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v20705 v24033 v30101 v34232 v30101 v34232 v41375 v41990 v35506 v\
    44969 v41641 v45484 v41641 v45484 v46409 v46584;v20706 v24034 v30111 v34243 v30102 v34233 v413\
    77 v41996 v35510 v44971 v41686 v45501 v41643 v45487 v46414 v46587;v20708 v24036 v30112 v34244 \
    v30105 v34236 v41379 v42000 v35509 v44972 v41684 v45503 v41645 v45493 v46418 v46592;v20709 v24\
    038 v30116 v34249 v30106 v34238 v41382 v41998 v35511 v44975 v41691 v45502 v41648 v45489 v4641\
    6 v46590"

/-- The serialization and relabeling witnesses for row 030 from column 000. -/
noncomputable def Row030From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v20705/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove202 v24033/EN.Certificate.ReplayGluingRows.Block072.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove228 v30101/EN.Certificate.ReplayGluingRows.Block072.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove244 v34232/EN.Certificate.ReplayGluingRows.B\
    lock072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 v30101/EN.Certificate.ReplayGlui\
    ngRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v34232/EN.Certificate.Re\
    playGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v41375/EN.Certif\
    icate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove304 v41990/E\
    N.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove327 \
    v35506/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move349 v44969/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove377 v41641/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove392 v45484/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove408 v41641/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove421 v45484/EN.Certificate.ReplayGluingRows.Block072.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove436 v46409/EN.Certificate.ReplayGluingRows.Block07\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove459 v46584/EN.Certificate.ReplayGluingRows\
    .Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove478;v20706/EN.Certificate.ReplayGl\
    uingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove204 v24034/EN.Certificate.\
    ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove230 v30111/EN.Cert\
    ificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove244 v34243\
    /EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove25\
    6 v30102/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove269 v34233/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove281 v41377/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove303 v41996/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove326 v35510/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove351 v44971/EN.Certificate.ReplayGluingRows.Block072.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove379 v41686/EN.Certificate.ReplayGluingRows.Block\
    072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove392 v45501/EN.Certificate.ReplayGluingRo\
    ws.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove408 v41643/EN.Certificate.Replay\
    GluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove421 v45487/EN.Certificat\
    e.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove436 v46414/EN.Ce\
    rtificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove458 v465\
    87/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    480;v20708/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove202 v24036/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove228 v30112/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove244 v34244/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove256 v30105/EN.Certificate.ReplayGluingRows.Block072.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove269 v34236/EN.Certificate.ReplayGluingRows.Block072.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v41379/EN.Certificate.ReplayGluingRows.Blo\
    ck072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove303 v42000/EN.Certificate.ReplayGluing\
    Rows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v35509/EN.Certificate.Repl\
    ayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove349 v44972/EN.Certific\
    ate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove377 v41684/EN.\
    Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove392 v4\
    5503/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve408 v41645/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove421 v45493/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove436 v46418/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove458 v46592/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove477;v20709/EN.Certificate.ReplayGluingRows.Block072.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove204 v24038/EN.Certificate.ReplayGluingRows.Block072.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove230 v30116/EN.Certificate.ReplayGluingRows.B\
    lock072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove244 v34249/EN.Certificate.ReplayGlui\
    ngRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 v30106/EN.Certificate.Re\
    playGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v34238/EN.Certif\
    icate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v41382/E\
    N.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove303 \
    v41998/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move326 v35511/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove351 v44975/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove379 v41691/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove392 v45502/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove408 v41648/EN.Certificate.ReplayGluingRows.Block072.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove421 v45489/EN.Certificate.ReplayGluingRows.Block07\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove436 v46416/EN.Certificate.ReplayGluingRows\
    .Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove458 v46590/EN.Certificate.ReplayGl\
    uingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove477"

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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v20711 v24040 v30118 v34251 v30118 v34251 v41385 v42015 v35527 \
    v44999 v41701 v45528 v41701 v45528 v46429 v46589;v20712 v24041 v30119 v34252 v30126 v34260 v41\
    387 v42019 v35523 v44993 v41693 v45530 v41708 v45549 v46433 v46593;v20714 v24044 v30123 v3425\
    7 v30127 v34262 v41390 v42017 v35529 v45003 v41706 v45529 v41711 v45541 v46431 v46590"

/-- The serialization and relabeling witnesses for row 031 from column 000. -/
noncomputable def Row031From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v20711/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove202 v24040/EN.Certificate.ReplayGluingRows.Block072.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove228 v30118/EN.Certificate.ReplayGluingRows.Block072\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove244 v34251/EN.Certificate.ReplayGluingRows.\
    Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 v30118/EN.Certificate.ReplayGlu\
    ingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v34251/EN.Certificate.R\
    eplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v41385/EN.Certi\
    ficate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove304 v42015/\
    EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove32\
    7 v35527/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove349 v44999/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove377 v41701/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove392 v45528/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove408 v41701/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove421 v45528/EN.Certificate.ReplayGluingRows.Block072.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove436 v46429/EN.Certificate.ReplayGluingRows.Block\
    072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove459 v46589/EN.Certificate.ReplayGluingRo\
    ws.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove480;v20712/EN.Certificate.Replay\
    GluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove203 v24041/EN.Certificat\
    e.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v30119/EN.Ce\
    rtificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove244 v342\
    52/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    256 v30126/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove269 v34260/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove281 v41387/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove303 v42019/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove326 v35523/EN.Certificate.ReplayGluingRows.Block072.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove350 v44993/EN.Certificate.ReplayGluingRows.Block072.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove378 v41693/EN.Certificate.ReplayGluingRows.Blo\
    ck072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove392 v45530/EN.Certificate.ReplayGluing\
    Rows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove408 v41708/EN.Certificate.Repl\
    ayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove421 v45549/EN.Certific\
    ate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove436 v46433/EN.\
    Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove458 v4\
    6593/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve479;v20714/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove202 v24044/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove228 v30123/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove244 v34257/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove256 v30127/EN.Certificate.ReplayGluingRows.Block072.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v34262/EN.Certificate.ReplayGluingRows.Block072.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v41390/EN.Certificate.ReplayGluingRows.B\
    lock072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove303 v42017/EN.Certificate.ReplayGlui\
    ngRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v35529/EN.Certificate.Re\
    playGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove349 v45003/EN.Certif\
    icate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove377 v41706/E\
    N.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove392 \
    v45529/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move408 v41711/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove421 v45541/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove436 v46431/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove458 v46590/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove479"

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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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

end EN.Certificate.ReplayGluingRows.Block072.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block072.Rows032From000

open EN.Certificate.ReplayGluingRows.Block072
    EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 032 starting at column 000. -/
noncomputable def Row032From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v20716 v24046 v30131 v34266 v30131 v34266 v41393 v42031 v3552\
    2 v44994 v41695 v45556 v41695 v45556 v46448 v46599;v20717 v24048 v30138 v34275 v30132 v34268 v\
    41396 v42029 v35524 v44997 v41717 v45553 v41698 v45543 v46445 v46597"

/-- The serialization and relabeling witnesses for row 032 from column 000. -/
noncomputable def Row032From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v20716/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove202 v24046/EN.Certificate.ReplayGluingRows.Block072.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove228 v30131/EN.Certificate.ReplayGluingRows.Block07\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove244 v34266/EN.Certificate.ReplayGluingRows\
    .Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 v30131/EN.Certificate.ReplayGl\
    uingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v34266/EN.Certificate.\
    ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v41393/EN.Cert\
    ificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove304 v42031\
    /EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove32\
    7 v35522/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove349 v44994/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove377 v41695/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove392 v45556/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove408 v41695/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove421 v45556/EN.Certificate.ReplayGluingRows.Block072.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove436 v46448/EN.Certificate.ReplayGluingRows.Block\
    072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove459 v46599/EN.Certificate.ReplayGluingRo\
    ws.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove478;v20717/EN.Certificate.Replay\
    GluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove204 v24048/EN.Certificat\
    e.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove230 v30138/EN.Ce\
    rtificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove244 v342\
    75/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    256 v30132/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove269 v34268/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove281 v41396/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove303 v42029/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove327 v35524/EN.Certificate.ReplayGluingRows.Block072.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove351 v44997/EN.Certificate.ReplayGluingRows.Block072.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove379 v41717/EN.Certificate.ReplayGluingRows.Blo\
    ck072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove392 v45553/EN.Certificate.ReplayGluing\
    Rows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove408 v41698/EN.Certificate.Repl\
    ayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove421 v45543/EN.Certific\
    ate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove436 v46445/EN.\
    Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove459 v4\
    6597/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve481"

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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v20719 v24052 v30141 v34282 v30141 v34282 v41400 v42027 v3553\
    2 v45010 v41726 v45542 v41726 v45542 v46443 v46595"

/-- The serialization and relabeling witnesses for row 033 from column 000. -/
noncomputable def Row033From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v20719/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove202 v24052/EN.Certificate.ReplayGluingRows.Block072.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove228 v30141/EN.Certificate.ReplayGluingRows.Block0\
    72.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove244 v34282/EN.Certificate.ReplayGluingRow\
    s.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 v30141/EN.Certificate.ReplayG\
    luingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v34282/EN.Certificate\
    .ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v41400/EN.Cer\
    tificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove304 v4202\
    7/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove3\
    27 v35532/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.m\
    askMove349 v45010/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0002.maskMove377 v41726/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0003.maskMove392 v45542/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0003.maskMove408 v41726/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0003.maskMove421 v45542/EN.Certificate.ReplayGluingRows.Block072.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0003.maskMove436 v46443/EN.Certificate.ReplayGluingRows.Bloc\
    k072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove459 v46595/EN.Certificate.ReplayGluingR\
    ows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove481"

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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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

end EN.Certificate.ReplayGluingRows.Block072.Rows032From000
end
