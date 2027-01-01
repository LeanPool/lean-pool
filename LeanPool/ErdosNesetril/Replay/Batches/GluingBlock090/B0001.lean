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
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Replay.Keys.P026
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

public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P027
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P071

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block090.Rows008From000

open EN.Certificate.ReplayGluingRows.Block090
    EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 012 starting at column 000. -/
noncomputable def Row012From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;v19950 v23796 v27957 v33420 v27957 v33420 v41126 v41908 v23800 v44815 v33433 v4515\
    2 v33433 v45152 v41923 v46389;v19951 v23797 v27962 v33429 v27958 v33421 v41133 v41913 v23797 v\
    44817 v33429 v45166 v33421 v45155 v41913 v46391;v10305 v13496 v13515 v14631;v19117 v22976 v279\
    49 v29374 v26182 v27025 v33391 v33950 v32602 v38294 v41130 v41239 v37059 v38837 v41918 v41961;\
    v10371 v13532 v13561 v14642;v19100 v22966 v27937 v29359 v26172 v27022 v33386 v33945 v32617 v38\
    289 v41137 v41238 v37056 v38834 v41916 v41968;v10385 v13478 v13614 v14620;v19108 v22957 v2793\
    6 v29349 v26163 v27015 v33375 v33933 v32634 v38288 v41136 v41229 v37057 v38833 v41915 v41954;v\
    19116 v22975 v27945 v29369 v26181 v27023 v33387 v33946 v32633 v38290 v41138 v41237 v37058 v388\
    35 v41917 v41967;v10396 v13591 v13514 v14628;v19120 v22980 v27951 v29376 v26185 v27027 v33393 \
    v33952 v32623 v38295 v41140 v41240 v37059 v38837 v41918 v41961;v20152 v23788 v28562 v32873 v29\
    104 v33399 v40968 v41208 v31335 v44809 v38312 v44916 v38890 v45134 v45138 v45443;v20137 v2377\
    8 v28536 v32855 v29111 v33386 v40962 v41200 v31313 v44805 v38289 v44895 v38881 v45130 v45132 v\
    45442;v20143 v23778 v28553 v32855 v29117 v33376 v40955 v41187 v31333 v44805 v38309 v44895 v389\
    03 v45129 v45136 v45432;v20149 v23785 v28545 v32864 v29123 v33396 v40963 v41199 v31332 v44806 \
    v38299 v44906 v38904 v45131 v45135 v45441;v20154 v23790 v28565 v32877 v29124 v33401 v40970 v41\
    206 v31326 v44812 v38311 v44915 v38890 v45138 v45134 v45443;v20468 v23961 v30011 v34061 v2935\
    3 v33938 v41220 v41942 v32868 v44898 v41214 v45426 v39454 v45301 v46376 v46412;v20483 v23975 v\
    30004 v34062 v29380 v33957 v41222 v41948 v32860 v44900 v41193 v45428 v39464 v45303 v46371 v464\
    39;v20488 v23966 v29991 v34040 v29387 v33945 v41200 v41940 v32881 v44895 v41238 v45421 v39481 \
    v45298 v46380 v46436;v20492 v23958 v30001 v34029 v29393 v33934 v41189 v41926 v32895 v44894 v41\
    244 v45409 v39500 v45297 v46366 v46400;v20496 v23973 v30009 v34050 v29399 v33955 v41210 v4193\
    3 v32894 v44896 v41231 v45410 v39501 v45299 v46373 v46427;v20497 v23977 v30019 v34067 v29400 v\
    33959 v41224 v41944 v32886 v44903 v41253 v45427 v39488 v45307 v46382 v46422"

/-- Consecutive entries of Row012From000Witnesses, part 0. -/
noncomputable def Row012From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;v19950/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMov\
    es.P\
    art0001.maskMove163 v23796/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove186 v27957/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove218 v33420/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove232 v27957/EN.Certificate.ReplayGluingRows.Block090.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove245 v33420/EN.Certificate.ReplayGluingRows.Blo\
    ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 v41126/EN.Certificate.ReplayGluing\
    Rows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 v41908/EN.Certificate.Repl\
    ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v23800/EN.Certific\
    ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove310 v44815/EN.\
    Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove332 v3\
    3433/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve369 v45152/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove382 v33433/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove399 v45152/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove413 v41923/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove432 v46389/EN.Certificate.ReplayGluingRows.Block090.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove461;v19951/EN.Certificate.ReplayGluingRows.Block090.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove166 v23797/EN.Certificate.ReplayGluingRows.B\
    lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove188 v27962/EN.Certificate.ReplayGlui\
    ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove219 v33429/EN.Certificate.Re\
    playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove232 v27958/EN.Certif\
    icate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove246 v33421/E\
    N.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 \
    v41133/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move270 v41913/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove290 v23797/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove312 v44817/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove334 v33429/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove369 v45166/EN.Certificate.ReplayGluingRows.Block090.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v33421/EN.Certificate.ReplayGluingRows.Block09\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove399 v45155/EN.Certificate.ReplayGluingRows\
    .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove414 v41913/EN.Certificate.ReplayGl\
    uingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove434 v46391/EN.Certificate.\
    ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove460;v10305/EN.Cert\
    ificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove59 v13496/\
    EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove11\
    8 v13515/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove152 v14631/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove155;v19117/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove167 v22976/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove189 v27949/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove221 v29374/EN.Certificate.ReplayGluingRows.Block090.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove233 v26182/EN.Certificate.ReplayGluingRows.Block\
    090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove247 v27025/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove258 v33391/EN.Certificate.Replay\
    GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v33950/EN.Certificat\
    e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove292 v32602/EN.Ce\
    rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove313 v382\
    94/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    337 v41130/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove371 v41239/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove384 v37059/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove400 v38837/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove415 v41918/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove435 v41961/EN.Certificate.ReplayGluingRows.Block090.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove463;v10371/EN.Certificate.ReplayGluingRows.Blo\
    ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove59 v13532/EN.Certificate.ReplayGluingR\
    ows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove119 v13561/EN.Certificate.Repla\
    yGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove153 v14642/EN.Certifica\
    te.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove157;v19100/EN.C\
    ertificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove167 v22\
    966/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMov\
    e189 v27937/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001\
    .maskMove220 v29359/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove233 v26172/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove247 v27022/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0002.maskMove257 v33386/EN.Certificate.ReplayGluingRows.Block090.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0002.maskMove274 v33945/EN.Certificate.ReplayGluingRows.Block090.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove292 v32617/EN.Certificate.ReplayGluingRows.Bl\
    ock090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove313 v38289/EN.Certificate.ReplayGluin\
    gRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v41137/EN.Certificate.Rep\
    layGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove372 v41238/EN.Certifi\
    cate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove384 v37056/EN\
    .Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove400 v\
    38834/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskM\
    ove415 v41916/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    03.maskMove435 v41968/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0003.maskMove463;v10385/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove59 v13478/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove119 v13614/EN.Certificate.ReplayGluingRows.Block090.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove152 v14620/EN.Certificate.ReplayGluingRows.Block090.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove159;v19108/EN.Certificate.ReplayGluingRows.B\
    lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove167 v22957/EN.Certificate.ReplayGlui\
    ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove189 v27936/EN.Certificate.Re\
    playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove221 v29349/EN.Certif\
    icate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove233 v26163/E\
    N.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove247 \
    v27015/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move258 v33375/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove274 v33933/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove292 v32634/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove313 v38288/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove337 v41136/EN.Certificate.ReplayGluingRows.Block090.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove372 v41229/EN.Certificate.ReplayGluingRows.Block09\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove384 v37057/EN.Certificate.ReplayGluingRows\
    .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove400 v38833/EN.Certificate.ReplayGl\
    uingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove415 v41915/EN.Certificate.\
    ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove436 v41954/EN.Cert\
    ificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove463;v19116\
    /EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove16\
    7 v22975/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove189 v27945/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove220 v29369/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove233 v26181/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove247 v27023/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove258 v33387/EN.Certificate.ReplayGluingRows.Block090.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v33946/EN.Certificate.ReplayGluingRows.Block\
    090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove292 v32633/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove313 v38290/EN.Certificate.Replay\
    GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v41138/EN.Certificat\
    e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove372 v41237/EN.Ce\
    rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove384 v370\
    58/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    400 v38835/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove415 v41917/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove435 v41967/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove463;v10396/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove60 v13591/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove119 v13514/EN.Certificate.ReplayGluingRows.Block090.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove153 v14628/EN.Certificate.ReplayGluingRows.Bloc\
    k090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove160;v19120/EN.Certificate.ReplayGluingR\
    ows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove167 v22980/EN.Certificate.Repla\
    yGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove189 v27951/EN.Certifica\
    te.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove221 v29376/EN.C\
    ertificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove233 v26\
    185/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMov\
    e247 v27027/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002\
    .maskMove258 v33393/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0002.maskMove274 v33952/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0002.maskMove292 v32623/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0002.maskMove313 v38295/EN.Certificate.ReplayGluingRows.Block090.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0002.maskMove337 v41140/EN.Certificate.ReplayGluingRows.Block090.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove372 v41240/EN.Certificate.ReplayGluingRows.Bl\
    ock090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove384 v37059/EN.Certificate.ReplayGluin\
    gRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove401 v38837/EN.Certificate.Rep\
    layGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove416 v41918/EN.Certifi\
    cate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove437 v41961/EN\
    .Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove464;v\
    20152/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
    ove168 v23788/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove190 v28562/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0001.maskMove222 v32873/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0001.maskMove234 v29104/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove248 v33399/EN.Certificate.ReplayGluingRows.Block090.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0002.maskMove259 v40968/EN.Certificate.ReplayGluingRows.Block090\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove276 v41208/EN.Certificate.ReplayGluingRows.\
    Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v31335/EN.Certificate.ReplayGlu\
    ingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v44809/EN.Certificate.R\
    eplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove338 v38312/EN.Certi\
    ficate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove374 v44916/\
    EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove38\
    5 v38890/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove402 v45134/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove417 v45138/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove441 v45443/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove466;v20137/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove168 v23778/EN.Certificate.ReplayGluingRows.Block090.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove190 v28536/EN.Certificate.ReplayGluingRows.Block\
    090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove222 v32855/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v29111/EN.Certificate.Replay\
    GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v33386/EN.Certificat\
    e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove259 v40962/EN.Ce\
    rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v412\
    00/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    294 v31313/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove314 v44805/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove338 v38289/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove374 v44895/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove385 v38881/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove403 v45130/EN.Certificate.ReplayGluingRows.Block090.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove417 v45132/EN.Certificate.ReplayGluingRows.Blo\
    ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove441 v45442/EN.Certificate.ReplayGluing\
    Rows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove465"

/-- Consecutive entries of Row012From000Witnesses, part 1. -/
noncomputable def Row012From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v20143/EN.Certificate.Repl\
    ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove168 v23778/EN.Certific\
    ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove192 v28553/EN.\
    Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove222 v3\
    2855/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve235 v29117/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove248 v33376/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove259 v40955/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove276 v41187/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove294 v31333/EN.Certificate.ReplayGluingRows.Block090.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v44805/EN.Certificate.ReplayGluingRows.Block090.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v38309/EN.Certificate.ReplayGluingRows.B\
    lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove374 v44895/EN.Certificate.ReplayGlui\
    ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove386 v38903/EN.Certificate.Re\
    playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove402 v45129/EN.Certif\
    icate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove418 v45136/E\
    N.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove441 \
    v45432/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move465;v20149/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove168 v23785/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove190 v28545/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove222 v32864/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove234 v29123/EN.Certificate.ReplayGluingRows.Block090.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v33396/EN.Certificate.ReplayGluingRows.Block09\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove259 v40963/EN.Certificate.ReplayGluingRows\
    .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove276 v41199/EN.Certificate.ReplayGl\
    uingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v31332/EN.Certificate.\
    ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v44806/EN.Cert\
    ificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove338 v38299\
    /EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove37\
    4 v44906/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove385 v38904/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove402 v45131/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove417 v45135/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove441 v45441/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove465;v20154/EN.Certificate.ReplayGluingRows.Block090.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove168 v23790/EN.Certificate.ReplayGluingRows.Block\
    090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove190 v28565/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove222 v32877/EN.Certificate.Replay\
    GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v29124/EN.Certificat\
    e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v33401/EN.Ce\
    rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove259 v409\
    70/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    276 v41206/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove294 v31326/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove314 v44812/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove338 v38311/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove374 v44915/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove385 v38890/EN.Certificate.ReplayGluingRows.Block090.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove403 v45138/EN.Certificate.ReplayGluingRows.Blo\
    ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove417 v45134/EN.Certificate.ReplayGluing\
    Rows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove441 v45443/EN.Certificate.Repl\
    ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove465;v20468/EN.Certific\
    ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove170 v23961/EN.\
    Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove193 v3\
    0011/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve223 v34061/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove236 v29353/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove249 v33938/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove260 v41220/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove277 v41942/EN.Certificate.ReplayGluingRows.Block090.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove296 v32868/EN.Certificate.ReplayGluingRows.Block090.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove316 v44898/EN.Certificate.ReplayGluingRows.B\
    lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove346 v41214/EN.Certificate.ReplayGlui\
    ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove375 v45426/EN.Certificate.Re\
    playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v39454/EN.Certif\
    icate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove404 v45301/E\
    N.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove420 \
    v46376/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move446 v46412/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove467;v20483/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove171 v23975/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove194 v30004/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove223 v34062/EN.Certificate.ReplayGluingRows.Block090.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v29380/EN.Certificate.ReplayGluingRows.Block09\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove249 v33957/EN.Certificate.ReplayGluingRows\
    .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove261 v41222/EN.Certificate.ReplayGl\
    uingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove277 v41948/EN.Certificate.\
    ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove296 v32860/EN.Cert\
    ificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove317 v44900\
    /EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove34\
    5 v41193/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove375 v45428/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove389 v39464/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove404 v45303/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove420 v46371/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove443 v46439/EN.Certificate.ReplayGluingRows.Block090.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove467;v20488/EN.Certificate.ReplayGluingRows.Block\
    090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove170 v23966/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove195 v29991/EN.Certificate.Replay\
    GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove224 v34040/EN.Certificat\
    e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v29387/EN.Ce\
    rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove249 v339\
    45/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    261 v41200/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove277 v41940/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove295 v32881/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove316 v44895/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove346 v41238/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove375 v45421/EN.Certificate.ReplayGluingRows.Block090.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove388 v39481/EN.Certificate.ReplayGluingRows.Blo\
    ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove404 v45298/EN.Certificate.ReplayGluing\
    Rows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove420 v46380/EN.Certificate.Repl\
    ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove445 v46436/EN.Certific\
    ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove467;v20492/EN.\
    Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove170 v2\
    3958/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve195 v30001/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove224 v34029/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove236 v29393/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove249 v33934/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove261 v41189/EN.Certificate.ReplayGluingRows.Block090.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove277 v41926/EN.Certificate.ReplayGluingRows.Block090.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove296 v32895/EN.Certificate.ReplayGluingRows.B\
    lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove316 v44894/EN.Certificate.ReplayGlui\
    ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove346 v41244/EN.Certificate.Re\
    playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove375 v45409/EN.Certif\
    icate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v39500/E\
    N.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove404 \
    v45297/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move420 v46366/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove445 v46400/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove467;v20496/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove170 v23973/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove195 v30009/EN.Certificate.ReplayGluingRows.Block090.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove224 v34050/EN.Certificate.ReplayGluingRows.Block09\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v29399/EN.Certificate.ReplayGluingRows\
    .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove249 v33955/EN.Certificate.ReplayGl\
    uingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove261 v41210/EN.Certificate.\
    ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove277 v41933/EN.Cert\
    ificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove296 v32894\
    /EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove31\
    6 v44896/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove346 v41231/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove375 v45410/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove388 v39501/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove404 v45299/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove420 v46373/EN.Certificate.ReplayGluingRows.Block090.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove445 v46427/EN.Certificate.ReplayGluingRows.Block\
    090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove467;v20497/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove170 v23977/EN.Certificate.Replay\
    GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove195 v30019/EN.Certificat\
    e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove224 v34067/EN.Ce\
    rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v294\
    00/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    249 v33959/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove261 v41224/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove277 v41944/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove296 v32886/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove316 v44903/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove346 v41253/EN.Certificate.ReplayGluingRows.Block090.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove375 v45427/EN.Certificate.ReplayGluingRows.Blo\
    ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v39488/EN.Certificate.ReplayGluing\
    Rows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove404 v45307/EN.Certificate.Repl\
    ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove420 v46382/EN.Certific\
    ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove445 v46422/EN.\
    Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove467"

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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
    ";;;;;;;;;;;;;v19950 v23800 v27957 v33433 v27957 v33433 v41126 v41923 v23796 v44815 v33420 v451\
    52 v33420 v45152 v41908 v46389;v10304 v13517 v13494 v14630;v19132 v22994 v27958 v29400 v26200 \
    v27042 v33421 v33959 v32601 v38346 v41133 v41224 v37088 v38872 v41913 v41944;v10370 v13565 v13\
    528 v14640;v19106 v22973 v27941 v29363 v26179 v27030 v33398 v33956 v32616 v38316 v41129 v4122\
    3 v37070 v38858 v41912 v41949;v10397 v13518 v13587 v14632;v19114 v22964 v27939 v29353 v26170 v\
    27020 v33379 v33938 v32630 v38307 v41128 v41220 v37078 v38849 v41911 v41942;v19127 v22988 v279\
    49 v29380 v26194 v27035 v33406 v33957 v32629 v38324 v41130 v41222 v37084 v38865 v41913 v41948;\
    v10384 v13616 v13474 v14616;v19141 v23008 v27960 v29402 v26212 v27047 v33423 v33960 v32622 v38\
    349 v41134 v41225 v37086 v38871 v41912 v41943;v20161 v23797 v28575 v32886 v29107 v33429 v4098\
    3 v41253 v31322 v44817 v38327 v44903 v38889 v45166 v45161 v45427;v20140 v23781 v28540 v32859 v\
    29114 v33394 v40967 v41223 v31311 v44807 v38291 v44897 v38877 v45149 v45151 v45429;v20146 v237\
    82 v28557 v32860 v29120 v33384 v40958 v41193 v31321 v44809 v38318 v44900 v38901 v45134 v45161 \
    v45428;v20153 v23789 v28549 v32868 v29129 v33411 v40973 v41214 v31320 v44811 v38301 v44898 v38\
    900 v45144 v45160 v45426;v20164 v23801 v28583 v32896 v29132 v33436 v40985 v41251 v31319 v4481\
    6 v38326 v44901 v38887 v45164 v45159 v45430;v20470 v23964 v30012 v34080 v29356 v33943 v41234 v\
    41958 v32867 v44912 v41217 v45448 v39453 v45319 v46378 v46416;v20485 v23978 v30005 v34086 v293\
    83 v33967 v41247 v41972 v32858 v44904 v41196 v45438 v39463 v45335 v46369 v46445;v20490 v23971 \
    v29996 v34046 v29390 v33953 v41207 v41949 v32880 v44918 v41241 v45429 v39480 v45328 v46392 v46\
    443;v20494 v23964 v30005 v34035 v29396 v33943 v41196 v41931 v32891 v44912 v41247 v45414 v3949\
    5 v45319 v46369 v46404;v20498 v23978 v30012 v34056 v29405 v33967 v41217 v41938 v32890 v44904 v\
    41234 v45418 v39496 v45335 v46378 v46431;v20500 v23981 v30021 v34100 v29408 v33971 v41256 v419\
    65 v32885 v44924 v41262 v45451 v39487 v45345 v46392 v46423"

/-- Consecutive entries of Row013From000Witnesses, part 0. -/
noncomputable def Row013From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;v19950/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMo\
    ves.\
    Part0001.maskMove165 v23800/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove186 v27957/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove219 v33433/EN.Certificate.ReplayGluingRows.Block090.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0001.maskMove232 v27957/EN.Certificate.ReplayGluingRows.Block090.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove246 v33433/EN.Certificate.ReplayGluingRows.Bl\
    ock090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 v41126/EN.Certificate.ReplayGluin\
    gRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v41923/EN.Certificate.Rep\
    layGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove289 v23796/EN.Certifi\
    cate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove310 v44815/EN\
    .Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove335 v\
    33420/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskM\
    ove369 v45152/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    02.maskMove383 v33420/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0003.maskMove399 v45152/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0003.maskMove414 v41908/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0003.maskMove434 v46389/EN.Certificate.ReplayGluingRows.Block090.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0003.maskMove459;v10304/EN.Certificate.ReplayGluingRows.Block090\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove60 v13517/EN.Certificate.ReplayGluingRows.B\
    lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove118 v13494/EN.Certificate.ReplayGlui\
    ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove152 v14630/EN.Certificate.Re\
    playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove156;v19132/EN.Certif\
    icate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove167 v22994/E\
    N.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove189 \
    v27958/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move220 v29400/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove233 v26200/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove247 v27042/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove257 v33421/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove274 v33959/EN.Certificate.ReplayGluingRows.Block090.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove293 v32601/EN.Certificate.ReplayGluingRows.Block09\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove313 v38346/EN.Certificate.ReplayGluingRows\
    .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v41133/EN.Certificate.ReplayGl\
    uingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove372 v41224/EN.Certificate.\
    ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove384 v37088/EN.Cert\
    ificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove400 v38872\
    /EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove41\
    5 v41913/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove439 v41944/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove464;v10370/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove60 v13565/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove119 v13528/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove153 v14640/EN.Certificate.ReplayGluingRows.Block090.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove160;v19106/EN.Certificate.ReplayGluingRows.Block0\
    90.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove167 v22973/EN.Certificate.ReplayGluingRow\
    s.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove189 v27941/EN.Certificate.ReplayG\
    luingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove220 v29363/EN.Certificate\
    .ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove233 v26179/EN.Cer\
    tificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove247 v2703\
    0/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove2\
    57 v33398/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.m\
    askMove274 v33956/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0002.maskMove292 v32616/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0002.maskMove313 v38316/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0002.maskMove337 v41129/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0002.maskMove372 v41223/EN.Certificate.ReplayGluingRows.Block090.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0003.maskMove384 v37070/EN.Certificate.ReplayGluingRows.Bloc\
    k090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove400 v38858/EN.Certificate.ReplayGluingR\
    ows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove415 v41912/EN.Certificate.Repla\
    yGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove437 v41949/EN.Certifica\
    te.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove464;v10397/EN.C\
    ertificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove59 v135\
    18/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    119 v13587/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove153 v14632/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove159;v19114/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove167 v22964/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove189 v27939/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove221 v29353/EN.Certificate.ReplayGluingRows.Block090.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove233 v26170/EN.Certificate.ReplayGluingRows.Blo\
    ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove247 v27020/EN.Certificate.ReplayGluing\
    Rows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove258 v33379/EN.Certificate.Repl\
    ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v33938/EN.Certific\
    ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove292 v32630/EN.\
    Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove313 v3\
    8307/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve337 v41128/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove372 v41220/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove384 v37078/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove400 v38849/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove415 v41911/EN.Certificate.ReplayGluingRows.Block090.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove439 v41942/EN.Certificate.ReplayGluingRows.Block090.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove464;v19127/EN.Certificate.ReplayGluingRows.B\
    lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove167 v22988/EN.Certificate.ReplayGlui\
    ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove189 v27949/EN.Certificate.Re\
    playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove220 v29380/EN.Certif\
    icate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove233 v26194/E\
    N.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove247 \
    v27035/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move258 v33406/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove274 v33957/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove293 v32629/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove313 v38324/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove337 v41130/EN.Certificate.ReplayGluingRows.Block090.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove372 v41222/EN.Certificate.ReplayGluingRows.Block09\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove384 v37084/EN.Certificate.ReplayGluingRows\
    .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove400 v38865/EN.Certificate.ReplayGl\
    uingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove415 v41913/EN.Certificate.\
    ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove437 v41948/EN.Cert\
    ificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove464;v10384\
    /EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove6\
    0 v13616/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove118 v13474/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove153 v14616/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove160;v19141/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove167 v23008/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove189 v27960/EN.Certificate.ReplayGluingRows.Block090.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove221 v29402/EN.Certificate.ReplayGluingRows.Block\
    090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove233 v26212/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove247 v27047/EN.Certificate.Replay\
    GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove257 v33423/EN.Certificat\
    e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v33960/EN.Ce\
    rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove293 v326\
    22/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    313 v38349/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove337 v41134/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove372 v41225/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove384 v37086/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove401 v38871/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove416 v41912/EN.Certificate.ReplayGluingRows.Block090.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove439 v41943/EN.Certificate.ReplayGluingRows.Blo\
    ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove464;v20161/EN.Certificate.ReplayGluing\
    Rows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove169 v23797/EN.Certificate.Repl\
    ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove191 v28575/EN.Certific\
    ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove222 v32886/EN.\
    Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v2\
    9107/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve248 v33429/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove259 v40983/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove276 v41253/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove294 v31322/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove315 v44817/EN.Certificate.ReplayGluingRows.Block090.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove339 v38327/EN.Certificate.ReplayGluingRows.Block090.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove374 v44903/EN.Certificate.ReplayGluingRows.B\
    lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove387 v38889/EN.Certificate.ReplayGlui\
    ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove402 v45166/EN.Certificate.Re\
    playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove418 v45161/EN.Certif\
    icate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove442 v45427/E\
    N.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove466;\
    v20140/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move168 v23781/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove190 v28540/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove222 v32859/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove234 v29114/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove248 v33394/EN.Certificate.ReplayGluingRows.Block090.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove259 v40967/EN.Certificate.ReplayGluingRows.Block09\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v41223/EN.Certificate.ReplayGluingRows\
    .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v31311/EN.Certificate.ReplayGl\
    uingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v44807/EN.Certificate.\
    ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove341 v38291/EN.Cert\
    ificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove374 v44897\
    /EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove38\
    5 v38877/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove403 v45149/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove417 v45151/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove441 v45429/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove466;v20146/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove168 v23782/EN.Certificate.ReplayGluingRows.Block090.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove192 v28557/EN.Certificate.ReplayGluingRows.Block\
    090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove222 v32860/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v29120/EN.Certificate.Replay\
    GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v33384/EN.Certificat\
    e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove259 v40958/EN.Ce\
    rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove276 v411\
    93/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    294 v31321/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove314 v44809/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove343 v38318/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove374 v44900/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove386 v38901/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove403 v45134/EN.Certificate.ReplayGluingRows.Block090.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove418 v45161/EN.Certificate.ReplayGluingRows.Blo\
    ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove441 v45428/EN.Certificate.ReplayGluing\
    Rows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove466"

/-- Consecutive entries of Row013From000Witnesses, part 1. -/
noncomputable def Row013From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v20153/EN.Certificate.Repl\
    ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove169 v23789/EN.Certific\
    ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove191 v28549/EN.\
    Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove222 v3\
    2868/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve234 v29129/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove248 v33411/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove259 v40973/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove276 v41214/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove294 v31320/EN.Certificate.ReplayGluingRows.Block090.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove315 v44811/EN.Certificate.ReplayGluingRows.Block090.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove339 v38301/EN.Certificate.ReplayGluingRows.B\
    lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove374 v44898/EN.Certificate.ReplayGlui\
    ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove387 v38900/EN.Certificate.Re\
    playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove403 v45144/EN.Certif\
    icate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove418 v45160/E\
    N.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove441 \
    v45426/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move466;v20164/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove168 v23801/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove190 v28583/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove222 v32896/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove234 v29132/EN.Certificate.ReplayGluingRows.Block090.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v33436/EN.Certificate.ReplayGluingRows.Block09\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove259 v40985/EN.Certificate.ReplayGluingRows\
    .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove276 v41251/EN.Certificate.ReplayGl\
    uingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v31319/EN.Certificate.\
    ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v44816/EN.Cert\
    ificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove341 v38326\
    /EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove37\
    4 v44901/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove387 v38887/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove403 v45164/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove418 v45159/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove441 v45430/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove466;v20470/EN.Certificate.ReplayGluingRows.Block090.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove170 v23964/EN.Certificate.ReplayGluingRows.Block\
    090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove193 v30012/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove223 v34080/EN.Certificate.Replay\
    GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v29356/EN.Certificat\
    e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove249 v33943/EN.Ce\
    rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove260 v412\
    34/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    277 v41958/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove295 v32867/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove316 v44912/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove344 v41217/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove375 v45448/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove388 v39453/EN.Certificate.ReplayGluingRows.Block090.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove404 v45319/EN.Certificate.ReplayGluingRows.Blo\
    ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove419 v46378/EN.Certificate.ReplayGluing\
    Rows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove446 v46416/EN.Certificate.Repl\
    ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove467;v20485/EN.Certific\
    ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove171 v23978/EN.\
    Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove194 v3\
    0005/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve223 v34086/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove236 v29383/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove249 v33967/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove260 v41247/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove277 v41972/EN.Certificate.ReplayGluingRows.Block090.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove295 v32858/EN.Certificate.ReplayGluingRows.Block090.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove317 v44904/EN.Certificate.ReplayGluingRows.B\
    lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove345 v41196/EN.Certificate.ReplayGlui\
    ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove375 v45438/EN.Certificate.Re\
    playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove388 v39463/EN.Certif\
    icate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove404 v45335/E\
    N.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove419 \
    v46369/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move443 v46445/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove468;v20490/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove170 v23971/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove195 v29996/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove224 v34046/EN.Certificate.ReplayGluingRows.Block090.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v29390/EN.Certificate.ReplayGluingRows.Block09\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove249 v33953/EN.Certificate.ReplayGluingRows\
    .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove261 v41207/EN.Certificate.ReplayGl\
    uingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove277 v41949/EN.Certificate.\
    ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 v32880/EN.Cert\
    ificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove316 v44918\
    /EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove34\
    6 v41241/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove375 v45429/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove388 v39480/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove404 v45328/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove420 v46392/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove445 v46443/EN.Certificate.ReplayGluingRows.Block090.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove467;v20494/EN.Certificate.ReplayGluingRows.Block\
    090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove170 v23964/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove195 v30005/EN.Certificate.Replay\
    GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove224 v34035/EN.Certificat\
    e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v29396/EN.Ce\
    rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove249 v339\
    43/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    261 v41196/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove277 v41931/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove296 v32891/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove316 v44912/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove346 v41247/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove375 v45414/EN.Certificate.ReplayGluingRows.Block090.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v39495/EN.Certificate.ReplayGluingRows.Blo\
    ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove404 v45319/EN.Certificate.ReplayGluing\
    Rows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove420 v46369/EN.Certificate.Repl\
    ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove445 v46404/EN.Certific\
    ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove467;v20498/EN.\
    Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove171 v2\
    3978/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve196 v30012/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove224 v34056/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove236 v29405/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove249 v33967/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove261 v41217/EN.Certificate.ReplayGluingRows.Block090.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove277 v41938/EN.Certificate.ReplayGluingRows.Block090.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove296 v32890/EN.Certificate.ReplayGluingRows.B\
    lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove317 v44904/EN.Certificate.ReplayGlui\
    ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove347 v41234/EN.Certificate.Re\
    playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove375 v45418/EN.Certif\
    icate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove388 v39496/E\
    N.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove404 \
    v45335/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move420 v46378/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove445 v46431/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove467;v20500/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove170 v23981/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove193 v30021/EN.Certificate.ReplayGluingRows.Block090.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove223 v34100/EN.Certificate.ReplayGluingRows.Block09\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v29408/EN.Certificate.ReplayGluingRows\
    .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove249 v33971/EN.Certificate.ReplayGl\
    uingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove260 v41256/EN.Certificate.\
    ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove277 v41965/EN.Cert\
    ificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 v32885\
    /EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove31\
    6 v44924/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove344 v41262/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove375 v45451/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove389 v39487/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove404 v45345/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove419 v46392/EN.Certificate.ReplayGluingRows.Block090.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove446 v46423/EN.Certificate.ReplayGluingRows.Block\
    090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove468"

/-- The serialization and relabeling witnesses for row 013 from column 000. -/
noncomputable def Row013From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  Row013From000WitnessesChunk0 ++ Row013From000WitnessesChunk1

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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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

end EN.Certificate.ReplayGluingRows.Block090.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block090.Rows008From000

open EN.Certificate.ReplayGluingRows.Block090
    EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 014 starting at column 000. -/
noncomputable def Row014From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;v03239 v03485;v08477 v09087 v10577 v10870;v03251 v03497;v08417 v09001 v10556 v10\
    849;v03185 v03431;v08391 v08969 v10549 v10842;v08437 v09027 v10563 v10856;v03181 v03427;v0846\
    4 v09074 v10570 v10863;v10043 v13118 v12721 v13303;v09847 v13081 v12638 v13310;v09973 v13081 v\
    12727 v13310;v09938 v13114 v12702 v13297;v10022 v13124 v12732 v13316;v11208 v13977 v14764 v150\
    00;v11215 v13984 v14778 v15014;v11101 v13913 v14757 v14993;v11148 v13866 v14744 v14979;v11182 \
    v13945 v14750 v14986;v11229 v14005 v14771 v15007"

/-- The serialization and relabeling witnesses for row 014 from column 000. -/
noncomputable def Row014From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;v03239/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove17 v03485/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove31;v08477/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove54 v09087/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove79 v10577/EN.Certificate.ReplayGluingRows.Block090.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove113 v10870/EN.Certificate.ReplayGluingRows.Block\
    090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove146;v03251/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove17 v03497/EN.Certificate.ReplayG\
    luingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove31;v08417/EN.Certificate.\
    ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove54 v09001/EN.Certi\
    ficate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove79 v10556/E\
    N.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove113 \
    v10849/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move146;v03185/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    000.maskMove16 v03431/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0000.maskMove30;v08391/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove55 v08969/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove80 v10549/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove113 v10842/EN.Certificate.ReplayGluingRows.Block090.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove146;v08437/EN.Certificate.ReplayGluingRows.Blo\
    ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove54 v09027/EN.Certificate.ReplayGluingR\
    ows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove79 v10563/EN.Certificate.Replay\
    GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove113 v10856/EN.Certificat\
    e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove146;v03181/EN.Ce\
    rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove18 v0342\
    7/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove3\
    2;v08464/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove55 v09074/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove80 v10570/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove113 v10863/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove146;v10043/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove56 v13118/EN.Certificate.ReplayGluingRows.Block090.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove83 v12721/EN.Certificate.ReplayGluingRows.Block090.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove115 v13303/EN.Certificate.ReplayGluingRows.B\
    lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove148;v09847/EN.Certificate.ReplayGlui\
    ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove56 v13081/EN.Certificate.Rep\
    layGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove81 v12638/EN.Certific\
    ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove114 v13310/EN.\
    Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove148;v0\
    9973/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve56 v13081/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove82 v12727/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove115 v13310/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove149;v09938/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove56 v13114/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove83 v12702/EN.Certificate.ReplayGluingRows.Block090.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove114 v13297/EN.Certificate.ReplayGluingRows.Block\
    090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove148;v10022/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove56 v13124/EN.Certificate.ReplayG\
    luingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove83 v12732/EN.Certificate.\
    ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove115 v13316/EN.Cert\
    ificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove148;v11208\
    /EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove5\
    7 v13977/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove84 v14764/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove117 v15000/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0001.maskMove150;v11215/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove57 v13984/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove84 v14778/EN.Certificate.ReplayGluingRows.Block090.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove117 v15014/EN.Certificate.ReplayGluingRows.Block090\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove150;v11101/EN.Certificate.ReplayGluingRows.\
    Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v13913/EN.Certificate.ReplayGlui\
    ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v14757/EN.Certificate.Rep\
    layGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove117 v14993/EN.Certifi\
    cate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove150;v11148/EN\
    .Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove58 v1\
    3866/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve85 v14744/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove117 v14979/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove150;v11182/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove57 v13945/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove84 v14750/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove117 v14986/EN.Certificate.ReplayGluingRows.Block090.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove150;v11229/EN.Certificate.ReplayGluingRows.Bloc\
    k090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v14005/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v14771/EN.Certificate.ReplayG\
    luingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove117 v15007/EN.Certificate\
    .ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove150"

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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
    ";;;;;;;;;;;;;;;v17719 v17850 v19191 v19719 v19191 v19719 v21163 v21274 v32541 v32576 v327\
      41 v32819 v32741 v32819 v33963 v34014;v08417 v09001 v10682 v10915;v17709 v17836 v19166 v\
      19686 v19169 v19689 v21145 v21268 v32543 v32578 v32744 v32822 v32762 v32840 v33966 v3401\
      7;v08391 v08969 v10472 v10792;v17705 v17831 v19158 v19677 v19152 v19670 v21140 v21264 v3\
      2529 v32564 v32739 v32817 v32714 v32792 v33939 v33990;v17713 v17841 v19173 v19694 v1918\
      2 v19704 v21153 v21273 v32542 v32577 v32742 v32820 v32761 v32839 v33965 v34016;v08464 v0\
      9074 v10528 v10822;v17717 v17848 v19190 v19718 v19187 v19715 v21159 v21269 v32536 v3257\
      1 v32740 v32818 v32733 v32811 v33957 v34008;v18341 v22425 v22324 v24407 v27685 v28770 v3\
      2327 v32848 v27599 v31665 v28422 v31714 v38817 v38990 v38860 v39081;v18305 v22408 v2227\
      9 v24387 v27659 v28736 v32300 v32813 v27573 v31685 v28387 v31725 v38820 v38993 v38863 v3\
      9084;v18326 v22408 v22303 v24387 v27642 v28717 v32273 v32783 v27588 v31685 v28404 v3172\
      5 v38818 v38991 v38861 v39082;v18320 v22415 v22296 v24378 v27666 v28744 v32292 v32804 v2\
      7564 v31657 v28377 v31706 v38801 v38988 v38844 v39079;v18338 v22427 v22318 v24408 v2767\
      7 v28762 v32313 v32834 v27608 v31696 v28431 v31729 v38822 v38995 v38865 v39086;v19285 v2\
      3106 v26364 v27178 v28013 v29467 v33493 v34002 v35079 v38442 v37386 v39115 v41154 v4129\
      6 v41937 v41997;v19286 v23107 v26365 v27180 v28026 v29486 v33511 v34022 v35075 v38431 v3\
      7375 v39098 v41182 v41347 v41971 v42025;v19263 v23090 v26340 v27154 v27992 v29443 v3347\
      8 v34009 v35050 v38420 v37354 v39074 v41178 v41341 v41964 v42023;v19271 v23082 v26331 v2\
      7135 v27973 v29422 v33448 v33980 v35070 v38413 v37345 v39064 v41148 v41273 v41930 v41985\
      \x3bv19277 v23096 v26348 v27145 v28000 v29452 v33469 v34001 v35057 v38402 v37324 v39041 \
      v41172 v41330 v41957 v42016;v19288 v23110 v26366 v27179 v28018 v29478 v33499 v34010 v350\
      81 v38443 v37387 v39116 v41164 v41315 v41948 v42004"

/-- Consecutive entries of Row015From000Witnesses, part 0. -/
noncomputable def Row015From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;;v17719/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mask\
    Move\
    s.Part0001.maskMove172 v17850/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0001.maskMove197 v19191/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove225 v19719/EN.Certificate.ReplayGluingRows.Block090.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove237 v19191/EN.Certificate.ReplayGluingRows.Block090\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove250 v19719/EN.Certificate.ReplayGluingRows.\
    Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v21163/EN.Certificate.ReplayGlu\
    ingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove279 v21274/EN.Certificate.R\
    eplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove300 v32541/EN.Certi\
    ficate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 v32576/\
    EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove34\
    8 v32741/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove376 v32819/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove390 v32741/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove405 v32819/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove421 v33963/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove448 v34014/EN.Certificate.ReplayGluingRows.Block090.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove470;v08417/EN.Certificate.ReplayGluingRows.Block\
    090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove61 v09001/EN.Certificate.ReplayGluingRow\
    s.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove120 v10682/EN.Certificate.ReplayG\
    luingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove154 v10915/EN.Certificate\
    .ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove161;v17709/EN.Cer\
    tificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove172 v1783\
    6/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove1\
    97 v19166/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove225 v19686/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0001.maskMove237 v19169/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0001.maskMove250 v19689/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0002.maskMove262 v21145/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0002.maskMove278 v21268/EN.Certificate.ReplayGluingRows.Block090.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0002.maskMove297 v32543/EN.Certificate.ReplayGluingRows.Bloc\
    k090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 v32578/EN.Certificate.ReplayGluingR\
    ows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove348 v32744/EN.Certificate.Repla\
    yGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove376 v32822/EN.Certifica\
    te.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove390 v32762/EN.C\
    ertificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove405 v32\
    840/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMov\
    e421 v33966/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003\
    .maskMove447 v34017/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0003.maskMove469;v08391/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove62 v08969/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove121 v10472/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove154 v10792/EN.Certificate.ReplayGluingRows.Block090.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove161;v17705/EN.Certificate.ReplayGluingRows.Blo\
    ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove174 v17831/EN.Certificate.ReplayGluing\
    Rows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove199 v19158/EN.Certificate.Repl\
    ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove225 v19677/EN.Certific\
    ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove237 v19152/EN.\
    Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove250 v1\
    9670/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve262 v21140/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove279 v21264/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove298 v32529/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove320 v32564/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove350 v32739/EN.Certificate.ReplayGluingRows.Block090.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove376 v32817/EN.Certificate.ReplayGluingRows.Block090.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove390 v32714/EN.Certificate.ReplayGluingRows.B\
    lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove405 v32792/EN.Certificate.ReplayGlui\
    ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove421 v33939/EN.Certificate.Re\
    playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove448 v33990/EN.Certif\
    icate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove470;v17713/E\
    N.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove173 \
    v17841/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move198 v19173/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove225 v19694/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove237 v19182/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove250 v19704/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove262 v21153/EN.Certificate.ReplayGluingRows.Block090.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove279 v21273/EN.Certificate.ReplayGluingRows.Block09\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove299 v32542/EN.Certificate.ReplayGluingRows\
    .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove319 v32577/EN.Certificate.ReplayGl\
    uingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove349 v32742/EN.Certificate.\
    ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove376 v32820/EN.Cert\
    ificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove390 v32761\
    /EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove40\
    5 v32839/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove421 v33965/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove447 v34016/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove469;v08464/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove62 v09074/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove121 v10528/EN.Certificate.ReplayGluingRows.Block090.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove154 v10822/EN.Certificate.ReplayGluingRows.Block0\
    90.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove162;v17717/EN.Certificate.ReplayGluingRow\
    s.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove174 v17848/EN.Certificate.ReplayG\
    luingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove199 v19190/EN.Certificate\
    .ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove225 v19718/EN.Cer\
    tificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove237 v1918\
    7/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove2\
    50 v19715/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.m\
    askMove262 v21159/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0002.maskMove279 v21269/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0002.maskMove301 v32536/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0002.maskMove320 v32571/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0002.maskMove350 v32740/EN.Certificate.ReplayGluingRows.Block090.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0002.maskMove376 v32818/EN.Certificate.ReplayGluingRows.Bloc\
    k090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove390 v32733/EN.Certificate.ReplayGluingR\
    ows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove405 v32811/EN.Certificate.Repla\
    yGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove421 v33957/EN.Certifica\
    te.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove448 v34008/EN.C\
    ertificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove470;v18\
    341/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMov\
    e175 v22425/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001\
    .maskMove200 v22324/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove226 v24407/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove238 v27685/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove251 v28770/EN.Certificate.ReplayGluingRows.Block090.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0002.maskMove263 v32327/EN.Certificate.ReplayGluingRows.Block090.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v32848/EN.Certificate.ReplayGluingRows.Bl\
    ock090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove302 v27599/EN.Certificate.ReplayGluin\
    gRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove321 v31665/EN.Certificate.Rep\
    layGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove351 v28422/EN.Certifi\
    cate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove377 v31714/EN\
    .Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove391 v\
    38817/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskM\
    ove407 v38990/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    03.maskMove422 v38860/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0003.maskMove450 v39081/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0003.maskMove471;v18305/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove175 v22408/EN.Certificate.ReplayGluingRows.Block090.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove200 v22279/EN.Certificate.ReplayGluingRows.Block090\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v24387/EN.Certificate.ReplayGluingRows.\
    Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove238 v27659/EN.Certificate.ReplayGlu\
    ingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v28736/EN.Certificate.R\
    eplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove263 v32300/EN.Certi\
    ficate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v32813/\
    EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove30\
    2 v27573/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove321 v31685/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove351 v28387/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove377 v31725/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove391 v38820/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove407 v38993/EN.Certificate.ReplayGluingRows.Block090.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove422 v38863/EN.Certificate.ReplayGluingRows.Block\
    090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove450 v39084/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove471;v18326/EN.Certificate.Replay\
    GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove175 v22408/EN.Certificat\
    e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove201 v22303/EN.Ce\
    rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v243\
    87/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    239 v27642/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove251 v28717/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove263 v32273/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove280 v32783/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove302 v27588/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove321 v31685/EN.Certificate.ReplayGluingRows.Block090.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove352 v28404/EN.Certificate.ReplayGluingRows.Blo\
    ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove377 v31725/EN.Certificate.ReplayGluing\
    Rows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove392 v38818/EN.Certificate.Repl\
    ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove407 v38991/EN.Certific\
    ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove422 v38861/EN.\
    Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove450 v3\
    9082/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve471;v18320/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove175 v22415/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove200 v22296/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove226 v24378/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove238 v27666/EN.Certificate.ReplayGluingRows.Block090.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v28744/EN.Certificate.ReplayGluingRows.Block090.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove263 v32292/EN.Certificate.ReplayGluingRows.B\
    lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v32804/EN.Certificate.ReplayGlui\
    ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove302 v27564/EN.Certificate.Re\
    playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove321 v31657/EN.Certif\
    icate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove351 v28377/E\
    N.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove377 \
    v31706/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move391 v38801/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove406 v38988/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove422 v38844/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove449 v39079/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove471;v18338/EN.Certificate.ReplayGluingRows.Block090.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove175 v22427/EN.Certificate.ReplayGluingRows.Block09\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove200 v22318/EN.Certificate.ReplayGluingRows\
    .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v24408/EN.Certificate.ReplayGl\
    uingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove238 v27677/EN.Certificate.\
    ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v28762/EN.Cert\
    ificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove263 v32313\
    /EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove28\
    0 v32834/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove302 v27608/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove321 v31696/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove351 v28431/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove377 v31729/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove393 v38822/EN.Certificate.ReplayGluingRows.Block090.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove407 v38995/EN.Certificate.ReplayGluingRows.Block\
    090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove422 v38865/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove450 v39086/EN.Certificate.Replay\
    GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove471"

/-- Consecutive entries of Row015From000Witnesses, part 1. -/
noncomputable def Row015From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v19285/EN.Certificat\
    e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove179 v23106/EN.Ce\
    rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove209 v263\
    64/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    228 v27178/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove242 v28013/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove253 v29467/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove266 v33493/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove283 v34002/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove306 v35079/EN.Certificate.ReplayGluingRows.Block090.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v38442/EN.Certificate.ReplayGluingRows.Blo\
    ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove360 v37386/EN.Certificate.ReplayGluing\
    Rows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove379 v39115/EN.Certificate.Repl\
    ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove396 v41154/EN.Certific\
    ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove410 v41296/EN.\
    Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove425 v4\
    1937/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve454 v41997/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove474;v19286/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove179 v23107/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove209 v26365/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove228 v27180/EN.Certificate.ReplayGluingRows.Block090.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v28026/EN.Certificate.ReplayGluingRows.Block090.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v29486/EN.Certificate.ReplayGluingRows.B\
    lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove266 v33511/EN.Certificate.ReplayGlui\
    ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove283 v34022/EN.Certificate.Re\
    playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove305 v35075/EN.Certif\
    icate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v38431/E\
    N.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove360 \
    v37375/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move379 v39098/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove396 v41182/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove410 v41347/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove425 v41971/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove454 v42025/EN.Certificate.ReplayGluingRows.Block090.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove475;v19263/EN.Certificate.ReplayGluingRows.Block09\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove179 v23090/EN.Certificate.ReplayGluingRows\
    .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove209 v26340/EN.Certificate.ReplayGl\
    uingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove228 v27154/EN.Certificate.\
    ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v27992/EN.Cert\
    ificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v29443\
    /EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove26\
    6 v33478/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove283 v34009/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove305 v35050/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove325 v38420/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove360 v37354/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove379 v39074/EN.Certificate.ReplayGluingRows.Block090.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove396 v41178/EN.Certificate.ReplayGluingRows.Block\
    090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove409 v41341/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove425 v41964/EN.Certificate.Replay\
    GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v42023/EN.Certificat\
    e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove475;v19271/EN.Ce\
    rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove180 v230\
    82/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    210 v26331/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove228 v27135/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove242 v27973/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove253 v29422/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove266 v33448/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove283 v33980/EN.Certificate.ReplayGluingRows.Block090.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove305 v35070/EN.Certificate.ReplayGluingRows.Blo\
    ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v38413/EN.Certificate.ReplayGluing\
    Rows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove361 v37345/EN.Certificate.Repl\
    ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove379 v39064/EN.Certific\
    ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove396 v41148/EN.\
    Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove410 v4\
    1273/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve425 v41930/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove454 v41985/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove474;v19277/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove179 v23096/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove209 v26348/EN.Certificate.ReplayGluingRows.Block090.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove228 v27145/EN.Certificate.ReplayGluingRows.Block090.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v28000/EN.Certificate.ReplayGluingRows.B\
    lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v29452/EN.Certificate.ReplayGlui\
    ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove266 v33469/EN.Certificate.Re\
    playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove283 v34001/EN.Certif\
    icate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove305 v35057/E\
    N.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 \
    v38402/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move360 v37324/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove379 v39041/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove396 v41172/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove409 v41330/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove425 v41957/EN.Certificate.ReplayGluingRows.Block090.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v42016/EN.Certificate.ReplayGluingRows.Block09\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove474;v19288/EN.Certificate.ReplayGluingRows\
    .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove179 v23110/EN.Certificate.ReplayGl\
    uingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove209 v26366/EN.Certificate.\
    ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove228 v27179/EN.Cert\
    ificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v28018\
    /EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove25\
    3 v29478/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove266 v33499/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove283 v34010/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove306 v35081/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove325 v38443/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove360 v37387/EN.Certificate.ReplayGluingRows.Block090.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove379 v39116/EN.Certificate.ReplayGluingRows.Block\
    090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove396 v41164/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove409 v41315/EN.Certificate.Replay\
    GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove425 v41948/EN.Certificat\
    e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v42004/EN.Ce\
    rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove475"

/-- The serialization and relabeling witnesses for row 015 from column 000. -/
noncomputable def Row015From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  Row015From000WitnessesChunk0 ++ Row015From000WitnessesChunk1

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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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

end EN.Certificate.ReplayGluingRows.Block090.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block090.Rows016From000

open EN.Certificate.ReplayGluingRows.Block090
    EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 016 starting at column 000. -/
noncomputable def Row016From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;v03267 v03513;v08397 v08975 v10661 v10896;v03206 v03452;v08356 v08927 v10633 v\
    10882;v08403 v08981 v10668 v10903;v03202 v03448;v08410 v08994 v10675 v10908;v09854 v13088 v126\
    45 v13354;v09805 v13061 v12592 v13367;v09826 v13067 v12613 v13373;v09819 v13074 v12606 v13335;\
    v09840 v13104 v12627 v13380;v11101 v13913 v14811 v15092;v11107 v13919 v14818 v15119;v11081 v13\
    900 v14786 v15107;v11088 v13845 v14733 v15062;v11094 v13906 v14793 v15081;v11114 v13932 v1482\
    5 v15112"

/-- The serialization and relabeling witnesses for row 016 from column 000. -/
noncomputable def Row016From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;v03267/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove17 v03513/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove31;v08397/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove54 v08975/EN.Certificate.ReplayGluingRows.Block090.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove79 v10661/EN.Certificate.ReplayGluingRows.Block090.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove113 v10896/EN.Certificate.ReplayGluingRows.Blo\
    ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove146;v03206/EN.Certificate.ReplayGluing\
    Rows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove16 v03452/EN.Certificate.Repla\
    yGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove30;v08356/EN.Certificat\
    e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove55 v08927/EN.Cer\
    tificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove80 v10633\
    /EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove11\
    3 v10882/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove146;v08403/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove54 v08981/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove79 v10668/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove113 v10903/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove146;v03202/EN.Certificate.ReplayGluingRows.Block090.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove18 v03448/EN.Certificate.ReplayGluingRows.Block090\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove32;v08410/EN.Certificate.ReplayGluingRows.B\
    lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove55 v08994/EN.Certificate.ReplayGluin\
    gRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove80 v10675/EN.Certificate.Repl\
    ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove113 v10908/EN.Certific\
    ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove147;v09854/EN.\
    Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove56 v13\
    088/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
    e81 v12645/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove114 v13354/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove148;v09805/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove56 v13061/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove81 v12592/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove114 v13367/EN.Certificate.ReplayGluingRows.Block090.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove148;v09826/EN.Certificate.ReplayGluingRows.Block\
    090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove56 v13067/EN.Certificate.ReplayGluingRow\
    s.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove81 v12613/EN.Certificate.ReplayGl\
    uingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove114 v13373/EN.Certificate.\
    ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove148;v09819/EN.Cert\
    ificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove56 v13074/\
    EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove81 \
    v12606/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move114 v13335/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove148;v09840/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove56 v13104/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove81 v12627/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove114 v13380/EN.Certificate.ReplayGluingRows.Block090.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove148;v11101/EN.Certificate.ReplayGluingRows.Block090.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove58 v13913/EN.Certificate.ReplayGluingRows.Bl\
    ock090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove85 v14811/EN.Certificate.ReplayGluing\
    Rows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v15092/EN.Certificate.Repl\
    ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove151;v11107/EN.Certific\
    ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v13919/EN.C\
    ertificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v148\
    18/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    116 v15119/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove150;v11081/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove57 v13900/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove84 v14786/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove116 v15107/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove150;v11088/EN.Certificate.ReplayGluingRows.Block090.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove58 v13845/EN.Certificate.ReplayGluingRows.Block0\
    90.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove85 v14733/EN.Certificate.ReplayGluingRows\
    .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v15062/EN.Certificate.ReplayGl\
    uingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove150;v11094/EN.Certificate.\
    ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v13906/EN.Certi\
    ficate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v14793/E\
    N.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 \
    v15081/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move150;v11114/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    000.maskMove58 v13932/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0000.maskMove85 v14825/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove116 v15112/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove151"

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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
    ";;;;;;;;;;;;;;;;;v17706 v17832 v19162 v19681 v19162 v19681 v21142 v21265 v32549 v32584 v32771 \
    v32849 v32771 v32849 v33972 v34023;v08356 v08927 v10451 v10771;v17700 v17825 v19154 v19672 v19\
    145 v19662 v21133 v21260 v32531 v32566 v32751 v32829 v32717 v32795 v33942 v33993;v17707 v1783\
    3 v19163 v19682 v19164 v19683 v21143 v21266 v32547 v32582 v32766 v32844 v32769 v32847 v33970 v\
    34021;v08410 v08994 v10507 v10816;v17708 v17835 v19168 v19688 v19165 v19685 v21144 v21267 v325\
    38 v32573 v32757 v32835 v32736 v32814 v33960 v34011;v18306 v22409 v22280 v24388 v27660 v28737 \
    v32302 v32815 v27569 v31662 v28383 v31711 v38819 v39014 v38862 v39105;v18298 v22404 v22271 v24\
    381 v27654 v28730 v32295 v32807 v27565 v31680 v28378 v31720 v38826 v39026 v38869 v39117;v1830\
    1 v22405 v22274 v24382 v27637 v28711 v32268 v32777 v27567 v31681 v28380 v31721 v38824 v39019 v\
    38867 v39110;v18300 v22406 v22273 v24374 v27655 v28731 v32287 v32798 v27556 v31654 v28368 v317\
    03 v38803 v39001 v38846 v39092;v18304 v22412 v22277 v24389 v27657 v28734 v32297 v32810 v27572 \
    v31686 v28386 v31726 v38828 v39028 v38871 v39119;v19263 v23090 v26343 v27157 v27989 v29439 v33\
    475 v33999 v35050 v38420 v37356 v39076 v41153 v41295 v41935 v41995;v19264 v23091 v26344 v2715\
    9 v27993 v29444 v33481 v34012 v35049 v38417 v37352 v39071 v41176 v41343 v41962 v42028;v19259 v\
    23087 v26337 v27151 v27986 v29436 v33473 v34005 v35045 v38415 v37349 v39068 v41174 v41340 v419\
    59 v42026;v19260 v23078 v26328 v27132 v27967 v29415 v33443 v33978 v35048 v38406 v37340 v39058 \
    v41147 v41272 v41928 v41983;v19261 v23088 v26338 v27142 v27987 v29437 v33464 v33996 v35046 v38\
    397 v37319 v39035 v41168 v41329 v41952 v42014;v19265 v23093 v26345 v27158 v27990 v29441 v3347\
    6 v34007 v35051 v38421 v37357 v39077 v41160 v41314 v41943 v42005"

/-- Consecutive entries of Row017From000Witnesses, part 0. -/
noncomputable def Row017From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;;;;v17706/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Ma\
    skMo\
    ves.Part0001.maskMove172 v17832/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove197 v19162/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove225 v19681/EN.Certificate.ReplayGluingRows.Block090.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove237 v19162/EN.Certificate.ReplayGluingRows.Block0\
    90.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove250 v19681/EN.Certificate.ReplayGluingRow\
    s.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v21142/EN.Certificate.ReplayG\
    luingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove279 v21265/EN.Certificate\
    .ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove298 v32549/EN.Cer\
    tificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 v3258\
    4/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove3\
    48 v32771/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.m\
    askMove376 v32849/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0003.maskMove390 v32771/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0003.maskMove405 v32849/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0003.maskMove421 v33972/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0003.maskMove448 v34023/EN.Certificate.ReplayGluingRows.Block090.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0003.maskMove470;v08356/EN.Certificate.ReplayGluingRows.Bloc\
    k090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove62 v08927/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove121 v10451/EN.Certificate.Replay\
    GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove154 v10771/EN.Certificat\
    e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove161;v17700/EN.Ce\
    rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove174 v178\
    25/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    199 v19154/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove225 v19672/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove237 v19145/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove250 v19662/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove262 v21133/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove279 v21260/EN.Certificate.ReplayGluingRows.Block090.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove298 v32531/EN.Certificate.ReplayGluingRows.Blo\
    ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove320 v32566/EN.Certificate.ReplayGluing\
    Rows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove350 v32751/EN.Certificate.Repl\
    ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove376 v32829/EN.Certific\
    ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove390 v32717/EN.\
    Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove405 v3\
    2795/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve421 v33942/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove448 v33993/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove470;v17707/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove173 v17833/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove198 v19163/EN.Certificate.ReplayGluingRows.Block090.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove225 v19682/EN.Certificate.ReplayGluingRows.Block090.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove237 v19164/EN.Certificate.ReplayGluingRows.B\
    lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove250 v19683/EN.Certificate.ReplayGlui\
    ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v21143/EN.Certificate.Re\
    playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove279 v21266/EN.Certif\
    icate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove298 v32547/E\
    N.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove319 \
    v32582/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move349 v32766/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove376 v32844/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove390 v32769/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove405 v32847/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove421 v33970/EN.Certificate.ReplayGluingRows.Block090.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove448 v34021/EN.Certificate.ReplayGluingRows.Block09\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove470;v08410/EN.Certificate.ReplayGluingRows\
    .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove62 v08994/EN.Certificate.ReplayGlu\
    ingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove121 v10507/EN.Certificate.R\
    eplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove154 v10816/EN.Certi\
    ficate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove161;v17708/\
    EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove17\
    4 v17835/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove199 v19168/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove225 v19688/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove237 v19165/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove250 v19685/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove262 v21144/EN.Certificate.ReplayGluingRows.Block090.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove279 v21267/EN.Certificate.ReplayGluingRows.Block\
    090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove300 v32538/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove320 v32573/EN.Certificate.Replay\
    GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove350 v32757/EN.Certificat\
    e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove376 v32835/EN.Ce\
    rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove390 v327\
    36/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    405 v32814/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove421 v33960/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove448 v34011/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove470;v18306/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove175 v22409/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove200 v22280/EN.Certificate.ReplayGluingRows.Block090.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v24388/EN.Certificate.ReplayGluingRows.Blo\
    ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove238 v27660/EN.Certificate.ReplayGluing\
    Rows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v28737/EN.Certificate.Repl\
    ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove263 v32302/EN.Certific\
    ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v32815/EN.\
    Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove302 v2\
    7569/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve321 v31662/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove351 v28383/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove377 v31711/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove391 v38819/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove406 v39014/EN.Certificate.ReplayGluingRows.Block090.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove422 v38862/EN.Certificate.ReplayGluingRows.Block090.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove449 v39105/EN.Certificate.ReplayGluingRows.B\
    lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove471;v18298/EN.Certificate.ReplayGlui\
    ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove175 v22404/EN.Certificate.Re\
    playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove200 v22271/EN.Certif\
    icate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v24381/E\
    N.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove238 \
    v27654/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move251 v28730/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove263 v32295/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove280 v32807/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove302 v27565/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove321 v31680/EN.Certificate.ReplayGluingRows.Block090.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove351 v28378/EN.Certificate.ReplayGluingRows.Block09\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove377 v31720/EN.Certificate.ReplayGluingRows\
    .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove391 v38826/EN.Certificate.ReplayGl\
    uingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove406 v39026/EN.Certificate.\
    ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove422 v38869/EN.Cert\
    ificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove449 v39117\
    /EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove47\
    1;v18301/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove175 v22405/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove200 v22274/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove226 v24382/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove238 v27637/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove251 v28711/EN.Certificate.ReplayGluingRows.Block090.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove263 v32268/EN.Certificate.ReplayGluingRows.Block\
    090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v32777/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove302 v27567/EN.Certificate.Replay\
    GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove321 v31681/EN.Certificat\
    e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove351 v28380/EN.Ce\
    rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove377 v317\
    21/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    391 v38824/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove406 v39019/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove422 v38867/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove449 v39110/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove471;v18300/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove175 v22406/EN.Certificate.ReplayGluingRows.Block090.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove200 v22273/EN.Certificate.ReplayGluingRows.Blo\
    ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v24374/EN.Certificate.ReplayGluing\
    Rows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove238 v27655/EN.Certificate.Repl\
    ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v28731/EN.Certific\
    ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove263 v32287/EN.\
    Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v3\
    2798/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve302 v27556/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove321 v31654/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove351 v28368/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove377 v31703/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove391 v38803/EN.Certificate.ReplayGluingRows.Block090.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove406 v39001/EN.Certificate.ReplayGluingRows.Block090.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove422 v38846/EN.Certificate.ReplayGluingRows.B\
    lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove449 v39092/EN.Certificate.ReplayGlui\
    ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove471;v18304/EN.Certificate.Re\
    playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove175 v22412/EN.Certif\
    icate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove200 v22277/E\
    N.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 \
    v24389/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move238 v27657/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove251 v28734/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove263 v32297/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove280 v32810/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove302 v27572/EN.Certificate.ReplayGluingRows.Block090.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove321 v31686/EN.Certificate.ReplayGluingRows.Block09\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove351 v28386/EN.Certificate.ReplayGluingRows\
    .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove377 v31726/EN.Certificate.ReplayGl\
    uingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove391 v38828/EN.Certificate.\
    ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove406 v39028/EN.Cert\
    ificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove422 v38871\
    /EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove44\
    9 v39119/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove471;v19263/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove180 v23090/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove210 v26343/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove228 v27157/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove242 v27989/EN.Certificate.ReplayGluingRows.Block090.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v29439/EN.Certificate.ReplayGluingRows.Block\
    090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove266 v33475/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove283 v33999/EN.Certificate.Replay\
    GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove306 v35050/EN.Certificat\
    e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v38420/EN.Ce\
    rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove361 v373\
    56/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    379 v39076/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove396 v41153/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove409 v41295/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove425 v41935/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove453 v41995/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove474"

/-- Consecutive entries of Row017From000Witnesses, part 1. -/
noncomputable def Row017From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v19264/EN.Certificate.ReplayGluingRows.Block090.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove179 v23091/EN.Certificate.ReplayGluingRows.Blo\
    ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove209 v26344/EN.Certificate.ReplayGluing\
    Rows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove228 v27159/EN.Certificate.Repl\
    ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v27993/EN.Certific\
    ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v29444/EN.\
    Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove266 v3\
    3481/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve283 v34012/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove305 v35049/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove325 v38417/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove360 v37352/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove379 v39071/EN.Certificate.ReplayGluingRows.Block090.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove396 v41176/EN.Certificate.ReplayGluingRows.Block090.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove409 v41343/EN.Certificate.ReplayGluingRows.B\
    lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove425 v41962/EN.Certificate.ReplayGlui\
    ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v42028/EN.Certificate.Re\
    playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove474;v19259/EN.Certif\
    icate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove179 v23087/E\
    N.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove209 \
    v26337/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move228 v27151/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove242 v27986/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove253 v29436/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove266 v33473/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove283 v34005/EN.Certificate.ReplayGluingRows.Block090.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove305 v35045/EN.Certificate.ReplayGluingRows.Block09\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v38415/EN.Certificate.ReplayGluingRows\
    .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove360 v37349/EN.Certificate.ReplayGl\
    uingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove379 v39068/EN.Certificate.\
    ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove396 v41174/EN.Cert\
    ificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove409 v41340\
    /EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove42\
    5 v41959/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove453 v42026/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove474;v19260/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove180 v23078/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove210 v26328/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove228 v27132/EN.Certificate.ReplayGluingRows.Block090.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v27967/EN.Certificate.ReplayGluingRows.Block\
    090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v29415/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove266 v33443/EN.Certificate.Replay\
    GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove283 v33978/EN.Certificat\
    e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove305 v35048/EN.Ce\
    rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v384\
    06/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    361 v37340/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove379 v39058/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove396 v41147/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove409 v41272/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove425 v41928/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove453 v41983/EN.Certificate.ReplayGluingRows.Block090.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove474;v19261/EN.Certificate.ReplayGluingRows.Blo\
    ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove179 v23088/EN.Certificate.ReplayGluing\
    Rows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove209 v26338/EN.Certificate.Repl\
    ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove228 v27142/EN.Certific\
    ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v27987/EN.\
    Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v2\
    9437/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve266 v33464/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove283 v33996/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove305 v35046/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove325 v38397/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove360 v37319/EN.Certificate.ReplayGluingRows.Block090.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove379 v39035/EN.Certificate.ReplayGluingRows.Block090.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove396 v41168/EN.Certificate.ReplayGluingRows.B\
    lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove409 v41329/EN.Certificate.ReplayGlui\
    ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove425 v41952/EN.Certificate.Re\
    playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v42014/EN.Certif\
    icate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove474;v19265/E\
    N.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove180 \
    v23093/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move210 v26345/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove228 v27158/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove242 v27990/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove253 v29441/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove266 v33476/EN.Certificate.ReplayGluingRows.Block090.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove283 v34007/EN.Certificate.ReplayGluingRows.Block09\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove306 v35051/EN.Certificate.ReplayGluingRows\
    .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v38421/EN.Certificate.ReplayGl\
    uingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove361 v37357/EN.Certificate.\
    ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove379 v39077/EN.Cert\
    ificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove396 v41160\
    /EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove40\
    9 v41314/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove425 v41943/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove453 v42005/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove474"

/-- The serialization and relabeling witnesses for row 017 from column 000. -/
noncomputable def Row017From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  Row017From000WitnessesChunk0 ++ Row017From000WitnessesChunk1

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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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

end EN.Certificate.ReplayGluingRows.Block090.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block090.Rows016From000

open EN.Certificate.ReplayGluingRows.Block090
    EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 018 starting at column 000. -/
noncomputable def Row018From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;v03156 v03402;v08349 v08920 v10444 v10764;v08363 v08934 v10458 v10778;v0316\
    8 v03414;v08384 v08962 v10465 v10785;v09903 v13050 v12668 v13217;v09812 v13040 v12599 v13224;v\
    09875 v13040 v12663 v13224;v09868 v13046 v12656 v13211;v09889 v13054 v12670 v13230;v11148 v138\
    66 v14712 v14939;v11155 v13873 v14719 v14953;v11088 v13845 v14701 v14932;v11127 v13838 v14694 \
    v14918;v11134 v13852 v14708 v14925;v11169 v13894 v14718 v14946"

/-- The serialization and relabeling witnesses for row 018 from column 000. -/
noncomputable def Row018From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;v03156/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove15 v03402/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove29;v08349/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove54 v08920/EN.Certificate.ReplayGluingRows.Block090.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove79 v10444/EN.Certificate.ReplayGluingRows.Block090.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove113 v10764/EN.Certificate.ReplayGluingRows.B\
    lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove146;v08363/EN.Certificate.ReplayGlui\
    ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove54 v08934/EN.Certificate.Rep\
    layGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove79 v10458/EN.Certific\
    ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove113 v10778/EN.\
    Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove146;v0\
    3168/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve18 v03414/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove32;v08384/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove54 v08962/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove79 v10465/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove113 v10785/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove146;v09903/EN.Certificate.ReplayGluingRows.Block090.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove56 v13050/EN.Certificate.ReplayGluingRows.Block0\
    90.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove83 v12668/EN.Certificate.ReplayGluingRows\
    .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove115 v13217/EN.Certificate.ReplayGl\
    uingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove148;v09812/EN.Certificate.\
    ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove56 v13040/EN.Certi\
    ficate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove81 v12599/E\
    N.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove114 \
    v13224/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move148;v09875/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    000.maskMove56 v13040/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0000.maskMove82 v12663/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove114 v13224/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove149;v09868/EN.Certificate.ReplayGluingRows.Block090.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0000.maskMove56 v13046/EN.Certificate.ReplayGluingRows.Block090.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove81 v12656/EN.Certificate.ReplayGluingRows.Blo\
    ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove114 v13211/EN.Certificate.ReplayGluing\
    Rows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove148;v09889/EN.Certificate.Repl\
    ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove56 v13054/EN.Certifica\
    te.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove83 v12670/EN.Ce\
    rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove114 v132\
    30/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    148;v11148/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove57 v13866/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove84 v14712/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove117 v14939/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove150;v11155/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove57 v13873/EN.Certificate.ReplayGluingRows.Block090.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v14719/EN.Certificate.ReplayGluingRows.Block09\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v14953/EN.Certificate.ReplayGluingRows\
    .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove150;v11088/EN.Certificate.ReplayGl\
    uingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v13845/EN.Certificate.R\
    eplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v14701/EN.Certif\
    icate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v14932/E\
    N.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove150;\
    v11127/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move57 v13838/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove84 v14694/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove116 v14918/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove150;v11134/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove57 v13852/EN.Certificate.ReplayGluingRows.Block090.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove84 v14708/EN.Certificate.ReplayGluingRows.Block090.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v14925/EN.Certificate.ReplayGluingRows.Blo\
    ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove150;v11169/EN.Certificate.ReplayGluing\
    Rows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v13894/EN.Certificate.Repla\
    yGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v14718/EN.Certificat\
    e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove117 v14946/EN.Ce\
    rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove150"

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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
    ";;;;;;;;;;;;;;;;;;;v17699 v17824 v19144 v19661 v19144 v19661 v21132 v21259 v32527 v32562 \
      v32712 v32790 v32712 v32790 v33936 v33987;v17701 v17826 v19146 v19663 v19156 v19674 v211\
      35 v21262 v32530 v32565 v32715 v32793 v32750 v32828 v33941 v33992;v08384 v08962 v10500 v\
      10809;v17704 v17830 v19151 v19669 v19157 v19676 v21139 v21263 v32528 v32563 v32713 v3279\
      1 v32731 v32809 v33938 v33989;v18314 v22401 v22289 v24371 v27652 v28728 v32285 v32796 v2\
      7577 v31661 v28392 v31710 v38801 v38960 v38844 v39051;v18299 v22397 v22272 v24366 v2764\
      6 v28721 v32278 v32788 v27566 v31675 v28379 v31717 v38804 v38963 v38847 v39054;v18309 v2\
      2397 v22283 v24366 v27636 v28710 v32266 v32775 v27575 v31675 v28389 v31717 v38802 v3896\
      1 v38845 v39052;v18308 v22398 v22282 v24365 v27647 v28722 v32277 v32787 v27557 v31653 v2\
      8369 v31702 v38799 v38958 v38842 v39049;v18312 v22403 v22286 v24372 v27649 v28725 v3228\
      0 v32791 v27580 v31679 v28395 v31719 v38806 v38965 v38849 v39056;v19271 v23082 v26324 v2\
      7127 v27980 v29429 v33456 v33988 v35070 v38413 v37337 v39055 v41152 v41292 v41934 v41992\
      \x3bv19272 v23083 v26325 v27129 v27984 v29434 v33462 v33994 v35068 v38408 v37333 v39050 \
      v41172 v41325 v41957 v42011;v19260 v23078 v26318 v27121 v27977 v29426 v33454 v33985 v350\
      48 v38406 v37330 v39047 v41169 v41322 v41953 v42010;v19267 v23077 v26317 v27119 v27966 v\
      29414 v33441 v33976 v35067 v38405 v37329 v39046 v41146 v41269 v41927 v41980;v19268 v2307\
      9 v26319 v27120 v27978 v29427 v33453 v33984 v35055 v38396 v37317 v39033 v41167 v41320 v4\
      1951 v42008;v19274 v23086 v26326 v27128 v27981 v29431 v33457 v33989 v35072 v38414 v3733\
      8 v39056 v41159 v41311 v41942 v42002"

/-- Consecutive entries of Row019From000Witnesses, part 0. -/
noncomputable def Row019From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;v17699/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.\
    Mask\
    Moves.Part0001.maskMove172 v17824/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0001.maskMove197 v19144/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0001.maskMove225 v19661/EN.Certificate.ReplayGluingRows.Block090.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove237 v19144/EN.Certificate.ReplayGluingRows.Bloc\
    k090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove250 v19661/EN.Certificate.ReplayGluingR\
    ows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v21132/EN.Certificate.Repla\
    yGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove279 v21259/EN.Certifica\
    te.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove298 v32527/EN.C\
    ertificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 v32\
    562/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMov\
    e348 v32712/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002\
    .maskMove376 v32790/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0003.maskMove390 v32712/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0003.maskMove405 v32790/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0003.maskMove421 v33936/EN.Certificate.ReplayGluingRows.Block090.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0003.maskMove448 v33987/EN.Certificate.ReplayGluingRows.Block090.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove470;v17701/EN.Certificate.ReplayGluingRows.Bl\
    ock090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove173 v17826/EN.Certificate.ReplayGluin\
    gRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove198 v19146/EN.Certificate.Rep\
    layGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove225 v19663/EN.Certifi\
    cate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove237 v19156/EN\
    .Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove250 v\
    19674/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskM\
    ove262 v21135/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    02.maskMove278 v21262/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0002.maskMove297 v32530/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0002.maskMove319 v32565/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0002.maskMove349 v32715/EN.Certificate.ReplayGluingRows.Block090.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0002.maskMove376 v32793/EN.Certificate.ReplayGluingRows.Block090\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove390 v32750/EN.Certificate.ReplayGluingRows.\
    Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove405 v32828/EN.Certificate.ReplayGlu\
    ingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove421 v33941/EN.Certificate.R\
    eplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove447 v33992/EN.Certi\
    ficate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove469;v08384/\
    EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove61 \
    v08962/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move120 v10500/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove154 v10809/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove162;v17704/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove172 v17830/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove197 v19151/EN.Certificate.ReplayGluingRows.Block090.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove225 v19669/EN.Certificate.ReplayGluingRows.Block09\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove237 v19157/EN.Certificate.ReplayGluingRows\
    .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove250 v19676/EN.Certificate.ReplayGl\
    uingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v21139/EN.Certificate.\
    ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 v21263/EN.Cert\
    ificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove297 v32528\
    /EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove31\
    8 v32563/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove348 v32713/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove376 v32791/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove390 v32731/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove405 v32809/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove421 v33938/EN.Certificate.ReplayGluingRows.Block090.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove447 v33989/EN.Certificate.ReplayGluingRows.Block\
    090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove469;v18314/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove175 v22401/EN.Certificate.Replay\
    GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove200 v22289/EN.Certificat\
    e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v24371/EN.Ce\
    rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove238 v276\
    52/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    251 v28728/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove263 v32285/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove280 v32796/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove302 v27577/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove321 v31661/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove351 v28392/EN.Certificate.ReplayGluingRows.Block090.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove377 v31710/EN.Certificate.ReplayGluingRows.Blo\
    ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove391 v38801/EN.Certificate.ReplayGluing\
    Rows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove407 v38960/EN.Certificate.Repl\
    ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove422 v38844/EN.Certific\
    ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove450 v39051/EN.\
    Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove471;v1\
    8299/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve175 v22397/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove200 v22272/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove226 v24366/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove238 v27646/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove251 v28721/EN.Certificate.ReplayGluingRows.Block090.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove263 v32278/EN.Certificate.ReplayGluingRows.Block090.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v32788/EN.Certificate.ReplayGluingRows.B\
    lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove302 v27566/EN.Certificate.ReplayGlui\
    ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove321 v31675/EN.Certificate.Re\
    playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove351 v28379/EN.Certif\
    icate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove377 v31717/E\
    N.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove391 \
    v38804/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move407 v38963/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove422 v38847/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove450 v39054/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove471;v18309/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove175 v22397/EN.Certificate.ReplayGluingRows.Block090.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove201 v22283/EN.Certificate.ReplayGluingRows.Block09\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v24366/EN.Certificate.ReplayGluingRows\
    .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove239 v27636/EN.Certificate.ReplayGl\
    uingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v28710/EN.Certificate.\
    ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove263 v32266/EN.Cert\
    ificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v32775\
    /EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove30\
    2 v27575/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove321 v31675/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove352 v28389/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove377 v31717/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove392 v38802/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove407 v38961/EN.Certificate.ReplayGluingRows.Block090.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove422 v38845/EN.Certificate.ReplayGluingRows.Block\
    090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove450 v39052/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove471;v18308/EN.Certificate.Replay\
    GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove175 v22398/EN.Certificat\
    e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove200 v22282/EN.Ce\
    rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v243\
    65/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    238 v27647/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove251 v28722/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove263 v32277/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove280 v32787/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove302 v27557/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove321 v31653/EN.Certificate.ReplayGluingRows.Block090.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove351 v28369/EN.Certificate.ReplayGluingRows.Blo\
    ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove377 v31702/EN.Certificate.ReplayGluing\
    Rows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove391 v38799/EN.Certificate.Repl\
    ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove407 v38958/EN.Certific\
    ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove422 v38842/EN.\
    Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove450 v3\
    9049/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve471;v18312/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove175 v22403/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove200 v22286/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove226 v24372/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove238 v27649/EN.Certificate.ReplayGluingRows.Block090.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v28725/EN.Certificate.ReplayGluingRows.Block090.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove263 v32280/EN.Certificate.ReplayGluingRows.B\
    lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v32791/EN.Certificate.ReplayGlui\
    ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove302 v27580/EN.Certificate.Re\
    playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove321 v31679/EN.Certif\
    icate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove351 v28395/E\
    N.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove377 \
    v31719/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move393 v38806/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove407 v38965/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove422 v38849/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove450 v39056/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove471;v19271/EN.Certificate.ReplayGluingRows.Block090.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove179 v23082/EN.Certificate.ReplayGluingRows.Block09\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove209 v26324/EN.Certificate.ReplayGluingRows\
    .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove228 v27127/EN.Certificate.ReplayGl\
    uingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v27980/EN.Certificate.\
    ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v29429/EN.Cert\
    ificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove266 v33456\
    /EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove28\
    3 v33988/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove305 v35070/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove325 v38413/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove360 v37337/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove379 v39055/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove396 v41152/EN.Certificate.ReplayGluingRows.Block090.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove410 v41292/EN.Certificate.ReplayGluingRows.Block\
    090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove425 v41934/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove454 v41992/EN.Certificate.Replay\
    GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove474;v19272/EN.Certificat\
    e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove179 v23083/EN.Ce\
    rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove209 v263\
    25/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    228 v27129/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove242 v27984/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove253 v29434/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove266 v33462/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove283 v33994/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove305 v35068/EN.Certificate.ReplayGluingRows.Block090.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v38408/EN.Certificate.ReplayGluingRows.Blo\
    ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove360 v37333/EN.Certificate.ReplayGluing\
    Rows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove379 v39050/EN.Certificate.Repl\
    ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove396 v41172/EN.Certific\
    ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove410 v41325/EN.\
    Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove425 v4\
    1957/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve454 v42011/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove474"

/-- Consecutive entries of Row019From000Witnesses, part 1. -/
noncomputable def Row019From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v19260/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove179 v23078/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove209 v26318/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove228 v27121/EN.Certificate.ReplayGluingRows.Block090.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v27977/EN.Certificate.ReplayGluingRows.Block090.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v29426/EN.Certificate.ReplayGluingRows.B\
    lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove266 v33454/EN.Certificate.ReplayGlui\
    ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove283 v33985/EN.Certificate.Re\
    playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove305 v35048/EN.Certif\
    icate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v38406/E\
    N.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove360 \
    v37330/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move379 v39047/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove396 v41169/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove410 v41322/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove425 v41953/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove454 v42010/EN.Certificate.ReplayGluingRows.Block090.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove474;v19267/EN.Certificate.ReplayGluingRows.Block09\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove179 v23077/EN.Certificate.ReplayGluingRows\
    .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove209 v26317/EN.Certificate.ReplayGl\
    uingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove228 v27119/EN.Certificate.\
    ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v27966/EN.Cert\
    ificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v29414\
    /EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove26\
    6 v33441/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove283 v33976/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove305 v35067/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove325 v38405/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove360 v37329/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove379 v39046/EN.Certificate.ReplayGluingRows.Block090.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove396 v41146/EN.Certificate.ReplayGluingRows.Block\
    090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove410 v41269/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove425 v41927/EN.Certificate.Replay\
    GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove454 v41980/EN.Certificat\
    e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove474;v19268/EN.Ce\
    rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove179 v230\
    79/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    209 v26319/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove228 v27120/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove242 v27978/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove253 v29427/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove266 v33453/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove283 v33984/EN.Certificate.ReplayGluingRows.Block090.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove305 v35055/EN.Certificate.ReplayGluingRows.Blo\
    ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v38396/EN.Certificate.ReplayGluing\
    Rows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove360 v37317/EN.Certificate.Repl\
    ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove379 v39033/EN.Certific\
    ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove396 v41167/EN.\
    Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove410 v4\
    1320/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve425 v41951/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove454 v42008/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove474;v19274/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove179 v23086/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove209 v26326/EN.Certificate.ReplayGluingRows.Block090.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove228 v27128/EN.Certificate.ReplayGluingRows.Block090.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v27981/EN.Certificate.ReplayGluingRows.B\
    lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v29431/EN.Certificate.ReplayGlui\
    ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove266 v33457/EN.Certificate.Re\
    playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove283 v33989/EN.Certif\
    icate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove305 v35072/E\
    N.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 \
    v38414/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move360 v37338/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove379 v39056/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove396 v41159/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove409 v41311/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove425 v41942/EN.Certificate.ReplayGluingRows.Block090.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v42002/EN.Certificate.ReplayGluingRows.Block09\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove475"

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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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

end EN.Certificate.ReplayGluingRows.Block090.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block090.Rows016From000

open EN.Certificate.ReplayGluingRows.Block090
    EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 020 starting at column 000. -/
noncomputable def Row020From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;v17711 v17838 v19171 v19691 v19171 v19691 v21148 v21271 v32546 v32581 v327\
    65 v32843 v32765 v32843 v33969 v34020;v08430 v09020 v10514 v10823;v17712 v17840 v19181 v19703 \
    v19172 v19693 v21152 v21269 v32537 v32572 v32756 v32834 v32734 v32812 v33959 v34010;v18332 v22\
    421 v22310 v24394 v27673 v28752 v32309 v32823 v27590 v31663 v28407 v31712 v38820 v39013 v3886\
    3 v39104;v18302 v22407 v22275 v24383 v27656 v28732 v32296 v32808 v27568 v31682 v28381 v31722 v\
    38827 v39023 v38870 v39114;v18323 v22407 v22299 v24383 v27639 v28713 v32269 v32778 v27583 v316\
    82 v28398 v31722 v38824 v39018 v38867 v39109;v18317 v22414 v22292 v24375 v27663 v28740 v32288 \
    v32799 v27559 v31655 v28371 v31704 v38804 v39000 v38847 v39091;v18330 v22423 v22307 v24395 v27\
    670 v28749 v32304 v32818 v27593 v31690 v28410 v31729 v38829 v39025 v38872 v39116;v19281 v2310\
    1 v26358 v27165 v28004 v29456 v33483 v34000 v35063 v38426 v37364 v39085 v41153 v41294 v41935 v\
    41994;v19282 v23102 v26359 v27167 v28008 v29461 v33489 v34018 v35062 v38423 v37360 v39080 v411\
    78 v41338 v41964 v42024;v19262 v23089 v26339 v27152 v27988 v29438 v33474 v34006 v35047 v38416 \
    v37350 v39069 v41175 v41335 v41960 v42021;v19269 v23080 v26330 v27133 v27969 v29417 v33444 v33\
    979 v35061 v38407 v37341 v39059 v41147 v41271 v41928 v41982;v19276 v23095 v26347 v27143 v2799\
    6 v29447 v33465 v33997 v35054 v38398 v37320 v39036 v41169 v41328 v41953 v42013;v19283 v23104 v\
    26360 v27166 v28005 v29458 v33484 v34008 v35064 v38427 v37365 v39086 v41161 v41313 v41944 v420\
    04"

/-- Consecutive entries of Row020From000Witnesses, part 0. -/
noncomputable def Row020From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;v17711/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
    .Mas\
    kMoves.Part0001.maskMove172 v17838/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove197 v19171/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove225 v19691/EN.Certificate.ReplayGluingRows.Block090.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove237 v19171/EN.Certificate.ReplayGluingRows.Blo\
    ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove250 v19691/EN.Certificate.ReplayGluing\
    Rows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v21148/EN.Certificate.Repl\
    ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove279 v21271/EN.Certific\
    ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove298 v32546/EN.\
    Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 v3\
    2581/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve348 v32765/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove376 v32843/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove390 v32765/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove405 v32843/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove421 v33969/EN.Certificate.ReplayGluingRows.Block090.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove448 v34020/EN.Certificate.ReplayGluingRows.Block090.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove470;v08430/EN.Certificate.ReplayGluingRows.B\
    lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove62 v09020/EN.Certificate.ReplayGluin\
    gRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove121 v10514/EN.Certificate.Rep\
    layGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove154 v10823/EN.Certifi\
    cate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove161;v17712/EN\
    .Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove174 v\
    17840/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
    ove199 v19181/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove225 v19703/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0001.maskMove237 v19172/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0001.maskMove250 v19693/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0002.maskMove262 v21152/EN.Certificate.ReplayGluingRows.Block090.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0002.maskMove278 v21269/EN.Certificate.ReplayGluingRows.Block090\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove300 v32537/EN.Certificate.ReplayGluingRows.\
    Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove320 v32572/EN.Certificate.ReplayGlu\
    ingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove350 v32756/EN.Certificate.R\
    eplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove376 v32834/EN.Certi\
    ficate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove390 v32734/\
    EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove40\
    5 v32812/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove421 v33959/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove448 v34010/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove470;v18332/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove175 v22421/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove200 v22310/EN.Certificate.ReplayGluingRows.Block090.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v24394/EN.Certificate.ReplayGluingRows.Block\
    090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove238 v27673/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v28752/EN.Certificate.Replay\
    GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove263 v32309/EN.Certificat\
    e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v32823/EN.Ce\
    rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove302 v275\
    90/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    321 v31663/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove351 v28407/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove377 v31712/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove391 v38820/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove406 v39013/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove422 v38863/EN.Certificate.ReplayGluingRows.Block090.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove449 v39104/EN.Certificate.ReplayGluingRows.Blo\
    ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove471;v18302/EN.Certificate.ReplayGluing\
    Rows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove175 v22407/EN.Certificate.Repl\
    ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove200 v22275/EN.Certific\
    ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v24383/EN.\
    Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove238 v2\
    7656/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve251 v28732/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove263 v32296/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove280 v32808/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove302 v27568/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove321 v31682/EN.Certificate.ReplayGluingRows.Block090.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove351 v28381/EN.Certificate.ReplayGluingRows.Block090.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove377 v31722/EN.Certificate.ReplayGluingRows.B\
    lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove391 v38827/EN.Certificate.ReplayGlui\
    ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove407 v39023/EN.Certificate.Re\
    playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove422 v38870/EN.Certif\
    icate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove450 v39114/E\
    N.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove471;\
    v18323/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move175 v22407/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove201 v22299/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove226 v24383/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove239 v27639/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove251 v28713/EN.Certificate.ReplayGluingRows.Block090.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove263 v32269/EN.Certificate.ReplayGluingRows.Block09\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v32778/EN.Certificate.ReplayGluingRows\
    .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove302 v27583/EN.Certificate.ReplayGl\
    uingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove321 v31682/EN.Certificate.\
    ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove352 v28398/EN.Cert\
    ificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove377 v31722\
    /EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove39\
    2 v38824/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove407 v39018/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove422 v38867/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove450 v39109/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove471;v18317/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove175 v22414/EN.Certificate.ReplayGluingRows.Block090.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove200 v22292/EN.Certificate.ReplayGluingRows.Block\
    090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v24375/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove238 v27663/EN.Certificate.Replay\
    GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v28740/EN.Certificat\
    e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove263 v32288/EN.Ce\
    rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v327\
    99/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    302 v27559/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove321 v31655/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove351 v28371/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove377 v31704/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove391 v38804/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove406 v39000/EN.Certificate.ReplayGluingRows.Block090.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove422 v38847/EN.Certificate.ReplayGluingRows.Blo\
    ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove449 v39091/EN.Certificate.ReplayGluing\
    Rows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove471;v18330/EN.Certificate.Repl\
    ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove175 v22423/EN.Certific\
    ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove200 v22307/EN.\
    Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v2\
    4395/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve238 v27670/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove251 v28749/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove263 v32304/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove280 v32818/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove302 v27593/EN.Certificate.ReplayGluingRows.Block090.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove321 v31690/EN.Certificate.ReplayGluingRows.Block090.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove351 v28410/EN.Certificate.ReplayGluingRows.B\
    lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove377 v31729/EN.Certificate.ReplayGlui\
    ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove391 v38829/EN.Certificate.Re\
    playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove407 v39025/EN.Certif\
    icate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove422 v38872/E\
    N.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove450 \
    v39116/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move471;v19281/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove180 v23101/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove210 v26358/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove228 v27165/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove242 v28004/EN.Certificate.ReplayGluingRows.Block090.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v29456/EN.Certificate.ReplayGluingRows.Block09\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove266 v33483/EN.Certificate.ReplayGluingRows\
    .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove283 v34000/EN.Certificate.ReplayGl\
    uingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove306 v35063/EN.Certificate.\
    ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v38426/EN.Cert\
    ificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove361 v37364\
    /EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove37\
    9 v39085/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove396 v41153/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove410 v41294/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove425 v41935/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove454 v41994/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove474;v19282/EN.Certificate.ReplayGluingRows.Block090.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove179 v23102/EN.Certificate.ReplayGluingRows.Block\
    090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove209 v26359/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove228 v27167/EN.Certificate.Replay\
    GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v28008/EN.Certificat\
    e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v29461/EN.Ce\
    rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove266 v334\
    89/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    283 v34018/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove305 v35062/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove325 v38423/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove360 v37360/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove379 v39080/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove396 v41178/EN.Certificate.ReplayGluingRows.Block090.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove410 v41338/EN.Certificate.ReplayGluingRows.Blo\
    ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove425 v41964/EN.Certificate.ReplayGluing\
    Rows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove454 v42024/EN.Certificate.Repl\
    ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove474;v19262/EN.Certific\
    ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove179 v23089/EN.\
    Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove209 v2\
    6339/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve228 v27152/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove242 v27988/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove253 v29438/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove266 v33474/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove283 v34006/EN.Certificate.ReplayGluingRows.Block090.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove305 v35047/EN.Certificate.ReplayGluingRows.Block090.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v38416/EN.Certificate.ReplayGluingRows.B\
    lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove360 v37350/EN.Certificate.ReplayGlui\
    ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove379 v39069/EN.Certificate.Re\
    playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove396 v41175/EN.Certif\
    icate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove410 v41335/E\
    N.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove425 \
    v41960/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move454 v42021/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove474"

/-- Consecutive entries of Row020From000Witnesses, part 1. -/
noncomputable def Row020From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v19269/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove180 v23080/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove210 v26330/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove228 v27133/EN.Certificate.ReplayGluingRows.Block090.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v27969/EN.Certificate.ReplayGluingRows.Block09\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v29417/EN.Certificate.ReplayGluingRows\
    .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove266 v33444/EN.Certificate.ReplayGl\
    uingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove283 v33979/EN.Certificate.\
    ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove305 v35061/EN.Cert\
    ificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v38407\
    /EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove36\
    1 v37341/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove379 v39059/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove396 v41147/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove410 v41271/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove425 v41928/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove454 v41982/EN.Certificate.ReplayGluingRows.Block090.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove474;v19276/EN.Certificate.ReplayGluingRows.Block\
    090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove179 v23095/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove209 v26347/EN.Certificate.Replay\
    GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove228 v27143/EN.Certificat\
    e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v27996/EN.Ce\
    rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v294\
    47/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    266 v33465/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove283 v33997/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove305 v35054/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove325 v38398/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove360 v37320/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove379 v39036/EN.Certificate.ReplayGluingRows.Block090.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove396 v41169/EN.Certificate.ReplayGluingRows.Blo\
    ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove409 v41328/EN.Certificate.ReplayGluing\
    Rows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove425 v41953/EN.Certificate.Repl\
    ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v42013/EN.Certific\
    ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove474;v19283/EN.\
    Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove180 v2\
    3104/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve210 v26360/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove228 v27166/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove242 v28005/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove253 v29458/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove266 v33484/EN.Certificate.ReplayGluingRows.Block090.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove283 v34008/EN.Certificate.ReplayGluingRows.Block090.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove306 v35064/EN.Certificate.ReplayGluingRows.B\
    lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v38427/EN.Certificate.ReplayGlui\
    ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove361 v37365/EN.Certificate.Re\
    playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove379 v39086/EN.Certif\
    icate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove396 v41161/E\
    N.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove409 \
    v41313/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move425 v41944/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove453 v42004/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove474"

/-- The serialization and relabeling witnesses for row 020 from column 000. -/
noncomputable def Row020From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  Row020From000WitnessesChunk0 ++ Row020From000WitnessesChunk1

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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
    ";;;;;;;;;;;;;;;;;;;;;v03152 v03398;v08457 v09067 v10521 v10815;v10008 v13086 v12693 v13264;v09\
    833 v13093 v12620 v13271;v09959 v13097 v12700 v13278;v09924 v13079 v12688 v13257;v09994 v1310\
    2 v12707 v13285;v11229 v14005 v14842 v15030;v11242 v14024 v14856 v15043;v11114 v13932 v14800 v\
    15038;v11169 v13894 v14751 v15024;v11195 v13964 v14836 v15031;v11255 v14050 v14849 v15037"

/-- The serialization and relabeling witnesses for row 021 from column 000. -/
noncomputable def Row021From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;v03152/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
      b7.MaskMoves.Part0000.maskMove17 v03398/EN.Certificate.ReplayGluingRows.Block090.SharedR\
      owsb657caa4c1b7.MaskMoves.Part0000.maskMove31;v08457/EN.Certificate.ReplayGluingRows.Blo\
      ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove54 v09067/EN.Certificate.ReplayG\
      luingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove79 v10521/EN.Certif\
      icate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove113 v1\
      0815/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
      maskMove147;v10008/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
      oves.Part0000.maskMove56 v13086/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657c\
      aa4c1b7.MaskMoves.Part0000.maskMove83 v12693/EN.Certificate.ReplayGluingRows.Block090.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove115 v13264/EN.Certificate.ReplayGluingRo\
      ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove148;v09833/EN.Certificate.\
      ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove56 v13093/EN\
      .Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
      e83 v12620/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0000.maskMove114 v13271/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0001.maskMove148;v09959/EN.Certificate.ReplayGluingRows.Block090.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0000.maskMove56 v13097/EN.Certificate.ReplayGluingRows.Bloc\
      k090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove83 v12700/EN.Certificate.ReplayGl\
      uingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove115 v13278/EN.Certif\
      icate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove148;v0\
      9924/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
      maskMove56 v13079/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMo\
      ves.Part0000.maskMove83 v12688/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0000.maskMove115 v13257/EN.Certificate.ReplayGluingRows.Block090.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove148;v09994/EN.Certificate.ReplayGluingRo\
      ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove56 v13102/EN.Certificate.R\
      eplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove83 v12707/EN.\
      Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
      115 v13285/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0001.maskMove148;v11229/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0000.maskMove58 v14005/EN.Certificate.ReplayGluingRows.Block090.SharedRow\
      sb657caa4c1b7.MaskMoves.Part0000.maskMove85 v14842/EN.Certificate.ReplayGluingRows.Block\
      090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove117 v15030/EN.Certificate.ReplayGl\
      uingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove151;v11242/EN.Certif\
      icate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v14\
      024/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
      askMove84 v14856/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMov\
      es.Part0000.maskMove117 v15043/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0001.maskMove151;v11114/EN.Certificate.ReplayGluingRows.Block090.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v13932/EN.Certificate.ReplayGluingRow\
      s.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v14800/EN.Certificate.Re\
      playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v15038/EN.\
      Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
      150;v11169/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0000.maskMove58 v13894/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.\
      MaskMoves.Part0000.maskMove85 v14751/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
      b657caa4c1b7.MaskMoves.Part0000.maskMove116 v15024/EN.Certificate.ReplayGluingRows.Block\
      090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove151;v11195/EN.Certificate.ReplayGl\
      uingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v13964/EN.Certifi\
      cate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v148\
      36/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
      skMove117 v15031/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMov\
      es.Part0001.maskMove150;v11255/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0000.maskMove57 v14050/EN.Certificate.ReplayGluingRows.Block090.Sha\
      redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v14849/EN.Certificate.ReplayGluingRows\
      .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove117 v15037/EN.Certificate.Re\
      playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove151"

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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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

end EN.Certificate.ReplayGluingRows.Block090.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block090.Rows016From000

open EN.Certificate.ReplayGluingRows.Block090
    EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 022 starting at column 000. -/
noncomputable def Row022From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;v17716 v17847 v19186 v19714 v19186 v19714 v21158 v21267 v32535 v32570 v3\
    2732 v32810 v32732 v32810 v33956 v34007;v18336 v22429 v22315 v24404 v27688 v28773 v32329 v3285\
    0 v27597 v31664 v28420 v31713 v38810 v38981 v38853 v39072;v18303 v22410 v22276 v24385 v27661 v\
    28738 v32301 v32814 v27571 v31683 v28385 v31723 v38813 v38984 v38856 v39075;v18324 v22411 v223\
    00 v24386 v27644 v28719 v32274 v32784 v27586 v31684 v28402 v31724 v38811 v38982 v38854 v39073;\
    v18318 v22417 v22293 v24377 v27668 v28746 v32293 v32805 v27562 v31656 v28375 v31705 v38800 v38\
    979 v38843 v39070;v18334 v22433 v22312 v24405 v27679 v28764 v32314 v32835 v27605 v31694 v2842\
    8 v31726 v38815 v38986 v38858 v39077;v19288 v23110 v26369 v27187 v28015 v29469 v33495 v34003 v\
    35081 v38443 v37389 v39118 v41155 v41297 v41938 v41998;v19290 v23113 v26370 v27189 v28029 v294\
    89 v33516 v34024 v35076 v38432 v37376 v39099 v41183 v41350 v41972 v42029;v19265 v23093 v26341 \
    v27156 v27994 v29445 v33480 v34011 v35051 v38421 v37355 v39075 v41179 v41342 v41965 v42027;v19\
    274 v23086 v26332 v27137 v27975 v29424 v33450 v33981 v35072 v38414 v37346 v39065 v41149 v4127\
    4 v41931 v41986;v19279 v23099 v26349 v27147 v28002 v29454 v33471 v34003 v35058 v38403 v37325 v\
    39042 v41173 v41331 v41958 v42017;v19292 v23117 v26371 v27188 v28020 v29480 v33501 v34011 v350\
    84 v38445 v37390 v39119 v41165 v41316 v41949 v42005"

/-- Consecutive entries of Row022From000Witnesses, part 0. -/
noncomputable def Row022From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;v17716/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.M\
    askMoves.Part0001.maskMove172 v17847/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove197 v19186/EN.Certificate.ReplayGluingRows.Block090.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove225 v19714/EN.Certificate.ReplayGluingRows.Block090.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove237 v19186/EN.Certificate.ReplayGluingRows.B\
    lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove250 v19714/EN.Certificate.ReplayGlui\
    ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v21158/EN.Certificate.Re\
    playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove279 v21267/EN.Certif\
    icate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove301 v32535/E\
    N.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 \
    v32570/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move348 v32732/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove376 v32810/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove390 v32732/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove405 v32810/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove421 v33956/EN.Certificate.ReplayGluingRows.Block090.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove448 v34007/EN.Certificate.ReplayGluingRows.Block09\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove470;v18336/EN.Certificate.ReplayGluingRows\
    .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove175 v22429/EN.Certificate.ReplayGl\
    uingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove200 v22315/EN.Certificate.\
    ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v24404/EN.Cert\
    ificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove238 v27688\
    /EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove25\
    1 v28773/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove263 v32329/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove280 v32850/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove302 v27597/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove321 v31664/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove351 v28420/EN.Certificate.ReplayGluingRows.Block090.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove377 v31713/EN.Certificate.ReplayGluingRows.Block\
    090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove391 v38810/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove407 v38981/EN.Certificate.Replay\
    GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove422 v38853/EN.Certificat\
    e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove450 v39072/EN.Ce\
    rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove471;v183\
    03/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    175 v22410/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove200 v22276/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove226 v24385/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove238 v27661/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove251 v28738/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove263 v32301/EN.Certificate.ReplayGluingRows.Block090.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v32814/EN.Certificate.ReplayGluingRows.Blo\
    ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove302 v27571/EN.Certificate.ReplayGluing\
    Rows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove321 v31683/EN.Certificate.Repl\
    ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove351 v28385/EN.Certific\
    ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove377 v31723/EN.\
    Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove393 v3\
    8813/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve407 v38984/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove422 v38856/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove450 v39075/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove471;v18324/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove175 v22411/EN.Certificate.ReplayGluingRows.Block090.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove201 v22300/EN.Certificate.ReplayGluingRows.Block090.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v24386/EN.Certificate.ReplayGluingRows.B\
    lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove239 v27644/EN.Certificate.ReplayGlui\
    ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v28719/EN.Certificate.Re\
    playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove263 v32274/EN.Certif\
    icate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v32784/E\
    N.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove302 \
    v27586/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move321 v31684/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove352 v28402/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove377 v31724/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove393 v38811/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove407 v38982/EN.Certificate.ReplayGluingRows.Block090.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove422 v38854/EN.Certificate.ReplayGluingRows.Block09\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove450 v39073/EN.Certificate.ReplayGluingRows\
    .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove471;v18318/EN.Certificate.ReplayGl\
    uingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove175 v22417/EN.Certificate.\
    ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove200 v22293/EN.Cert\
    ificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v24377\
    /EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove23\
    8 v27668/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove251 v28746/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove263 v32293/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove280 v32805/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove302 v27562/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove321 v31656/EN.Certificate.ReplayGluingRows.Block090.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove351 v28375/EN.Certificate.ReplayGluingRows.Block\
    090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove377 v31705/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove391 v38800/EN.Certificate.Replay\
    GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove406 v38979/EN.Certificat\
    e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove422 v38843/EN.Ce\
    rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove449 v390\
    70/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    471;v18334/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove175 v22433/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove200 v22312/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove226 v24405/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove238 v27679/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove251 v28764/EN.Certificate.ReplayGluingRows.Block090.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove263 v32314/EN.Certificate.ReplayGluingRows.Blo\
    ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v32835/EN.Certificate.ReplayGluing\
    Rows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove302 v27605/EN.Certificate.Repl\
    ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove321 v31694/EN.Certific\
    ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove351 v28428/EN.\
    Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove377 v3\
    1726/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve393 v38815/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove407 v38986/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove422 v38858/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove450 v39077/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove471;v19288/EN.Certificate.ReplayGluingRows.Block090.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove180 v23110/EN.Certificate.ReplayGluingRows.Block090.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove210 v26369/EN.Certificate.ReplayGluingRows.B\
    lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove228 v27187/EN.Certificate.ReplayGlui\
    ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v28015/EN.Certificate.Re\
    playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v29469/EN.Certif\
    icate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove266 v33495/E\
    N.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove283 \
    v34003/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move306 v35081/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove326 v38443/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove361 v37389/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove379 v39118/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove396 v41155/EN.Certificate.ReplayGluingRows.Block090.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove410 v41297/EN.Certificate.ReplayGluingRows.Block09\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove425 v41938/EN.Certificate.ReplayGluingRows\
    .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove454 v41998/EN.Certificate.ReplayGl\
    uingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove474;v19290/EN.Certificate.\
    ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove179 v23113/EN.Cert\
    ificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove209 v26370\
    /EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove22\
    8 v27189/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove242 v28029/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove253 v29489/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove266 v33516/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove283 v34024/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove306 v35076/EN.Certificate.ReplayGluingRows.Block090.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v38432/EN.Certificate.ReplayGluingRows.Block\
    090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove360 v37376/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove379 v39099/EN.Certificate.Replay\
    GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove396 v41183/EN.Certificat\
    e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove409 v41350/EN.Ce\
    rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove425 v419\
    72/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    453 v42029/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove475;v19265/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove179 v23093/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove209 v26341/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove228 v27156/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove242 v27994/EN.Certificate.ReplayGluingRows.Block090.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v29445/EN.Certificate.ReplayGluingRows.Blo\
    ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove266 v33480/EN.Certificate.ReplayGluing\
    Rows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove283 v34011/EN.Certificate.Repl\
    ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove305 v35051/EN.Certific\
    ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v38421/EN.\
    Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove360 v3\
    7355/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve379 v39075/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove396 v41179/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove409 v41342/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove425 v41965/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove453 v42027/EN.Certificate.ReplayGluingRows.Block090.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove475;v19274/EN.Certificate.ReplayGluingRows.Block090.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove180 v23086/EN.Certificate.ReplayGluingRows.B\
    lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove210 v26332/EN.Certificate.ReplayGlui\
    ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove228 v27137/EN.Certificate.Re\
    playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v27975/EN.Certif\
    icate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v29424/E\
    N.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove266 \
    v33450/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move283 v33981/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove306 v35072/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove326 v38414/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove361 v37346/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove379 v39065/EN.Certificate.ReplayGluingRows.Block090.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove396 v41149/EN.Certificate.ReplayGluingRows.Block09\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove410 v41274/EN.Certificate.ReplayGluingRows\
    .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove425 v41931/EN.Certificate.ReplayGl\
    uingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove454 v41986/EN.Certificate.\
    ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove474"

/-- Consecutive entries of Row022From000Witnesses, part 1. -/
noncomputable def Row022From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v19279/EN.Cert\
    ificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove179 v23099\
    /EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove20\
    9 v26349/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove228 v27147/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove242 v28002/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove253 v29454/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove266 v33471/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove283 v34003/EN.Certificate.ReplayGluingRows.Block090.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove305 v35058/EN.Certificate.ReplayGluingRows.Block\
    090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v38403/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove360 v37325/EN.Certificate.Replay\
    GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove379 v39042/EN.Certificat\
    e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove396 v41173/EN.Ce\
    rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove409 v413\
    31/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    425 v41958/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove453 v42017/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove474;v19292/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove179 v23117/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove209 v26371/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove228 v27188/EN.Certificate.ReplayGluingRows.Block090.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v28020/EN.Certificate.ReplayGluingRows.Blo\
    ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v29480/EN.Certificate.ReplayGluing\
    Rows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove266 v33501/EN.Certificate.Repl\
    ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove283 v34011/EN.Certific\
    ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove306 v35084/EN.\
    Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v3\
    8445/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve360 v37390/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove379 v39119/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove396 v41165/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove409 v41316/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove425 v41949/EN.Certificate.ReplayGluingRows.Block090.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v42005/EN.Certificate.ReplayGluingRows.Block090.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove475"

/-- The serialization and relabeling witnesses for row 022 from column 000. -/
noncomputable def Row022From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  Row022From000WitnessesChunk0 ++ Row022From000WitnessesChunk1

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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
    ";;;;;;;;;;;;;;;;;;;;;;;v19924 v23586 v27685 v32451 v27685 v32451 v38817 v40953 v23573 v43\
      825 v32327 v43892 v32327 v43892 v38860 v44209;v19908 v23577 v27643 v32432 v27642 v32431 \
      v38818 v40937 v23552 v43826 v32275 v43905 v32273 v43894 v38861 v44212;v19919 v23577 v276\
      73 v32432 v27659 v32422 v38820 v40922 v23565 v43826 v32309 v43905 v32300 v43893 v38863 v\
      44211;v19914 v23583 v27652 v32440 v27666 v32445 v38801 v40932 v23559 v43821 v32285 v4387\
      7 v32292 v43891 v38844 v44191;v19922 v23587 v27682 v32458 v27677 v32452 v38822 v40951 v2\
      3569 v43827 v32320 v43907 v32313 v43895 v38865 v44215;v20304 v23860 v29847 v33714 v2882\
      1 v32995 v41046 v41333 v32413 v44856 v41061 v45240 v38598 v44957 v45332 v45505;v20308 v2\
      3864 v29847 v33720 v28827 v33001 v41061 v41353 v32412 v44862 v41046 v45258 v38599 v4496\
      4 v45332 v45559;v20280 v23848 v29827 v33690 v28781 v32973 v41031 v41318 v32376 v44838 v4\
      1012 v45225 v38539 v44942 v45341 v45545;v20287 v23841 v29836 v33680 v28791 v32963 v4100\
      1 v41276 v32393 v44829 v41022 v45183 v38560 v44931 v45316 v45469;v20300 v23856 v29836 v3\
      3699 v28815 v32989 v41022 v41299 v32386 v44846 v41001 v45206 v38569 v44956 v45316 v45532\
      \x3bv20309 v23865 v29853 v33729 v28828 v33002 v41052 v41344 v32404 v44852 v41065 v45246 \
      v38584 v44943 v45325 v45515"

/-- The serialization and relabeling witnesses for row 023 from column 000. -/
noncomputable def Row023From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;v19924/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0001.maskMove176 v23586/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove202 v27685/EN.Certificate.ReplayGluingRows.Block090.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove227 v32451/EN.Certificate.ReplayGluingRows.Block090\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove240 v27685/EN.Certificate.ReplayGluingRows.\
    Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v32451/EN.Certificate.ReplayGlu\
    ingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove264 v38817/EN.Certificate.R\
    eplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v40953/EN.Certi\
    ficate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove304 v23573/\
    EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove32\
    2 v43825/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove353 v32327/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove378 v43892/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove394 v32327/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove408 v43892/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove423 v38860/EN.Certificate.ReplayGluingRows.Block090.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove451 v44209/EN.Certificate.ReplayGluingRows.Block\
    090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove472;v19908/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove176 v23577/EN.Certificate.Replay\
    GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove202 v27643/EN.Certificat\
    e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove227 v32432/EN.Ce\
    rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove240 v276\
    42/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    252 v32431/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove264 v38818/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove281 v40937/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove303 v23552/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove322 v43826/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove353 v32275/EN.Certificate.ReplayGluingRows.Block090.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove378 v43905/EN.Certificate.ReplayGluingRows.Blo\
    ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove394 v32273/EN.Certificate.ReplayGluing\
    Rows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove408 v43894/EN.Certificate.Repl\
    ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove423 v38861/EN.Certific\
    ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove451 v44212/EN.\
    Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove472;v1\
    9919/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve178 v23577/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove207 v27673/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove227 v32432/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove241 v27659/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove252 v32422/EN.Certificate.ReplayGluingRows.Block090.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove264 v38820/EN.Certificate.ReplayGluingRows.Block090.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v40922/EN.Certificate.ReplayGluingRows.B\
    lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove304 v23565/EN.Certificate.ReplayGlui\
    ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove324 v43826/EN.Certificate.Re\
    playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove358 v32309/EN.Certif\
    icate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove378 v43905/E\
    N.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove395 \
    v32300/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move408 v43893/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove423 v38863/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove451 v44211/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove472;v19914/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove177 v23583/EN.Certificate.ReplayGluingRows.Block090.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove203 v27652/EN.Certificate.ReplayGluingRows.Block09\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove227 v32440/EN.Certificate.ReplayGluingRows\
    .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove240 v27666/EN.Certificate.ReplayGl\
    uingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v32445/EN.Certificate.\
    ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove264 v38801/EN.Cert\
    ificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove282 v40932\
    /EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove30\
    4 v23559/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove323 v43821/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove354 v32285/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove378 v43877/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove394 v32292/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove408 v43891/EN.Certificate.ReplayGluingRows.Block090.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove423 v38844/EN.Certificate.ReplayGluingRows.Block\
    090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove452 v44191/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove473;v19922/EN.Certificate.Replay\
    GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove178 v23587/EN.Certificat\
    e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove204 v27682/EN.Ce\
    rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove227 v324\
    58/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    240 v27677/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove252 v32452/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove264 v38822/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove281 v40951/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove304 v23569/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove324 v43827/EN.Certificate.ReplayGluingRows.Block090.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove355 v32320/EN.Certificate.ReplayGluingRows.Blo\
    ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove378 v43907/EN.Certificate.ReplayGluing\
    Rows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove394 v32313/EN.Certificate.Repl\
    ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove408 v43895/EN.Certific\
    ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove423 v38865/EN.\
    Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove451 v4\
    4215/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve472;v20304/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove181 v23860/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove211 v29847/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove230 v33714/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove243 v28821/EN.Certificate.ReplayGluingRows.Block090.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v32995/EN.Certificate.ReplayGluingRows.Block090.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v41046/EN.Certificate.ReplayGluingRows.B\
    lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove284 v41333/EN.Certificate.ReplayGlui\
    ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove307 v32413/EN.Certificate.Re\
    playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove327 v44856/EN.Certif\
    icate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove362 v41061/E\
    N.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove380 \
    v45240/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move397 v38598/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove411 v44957/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove428 v45332/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove456 v45505/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove476;v20308/EN.Certificate.ReplayGluingRows.Block090.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove181 v23864/EN.Certificate.ReplayGluingRows.Block09\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove211 v29847/EN.Certificate.ReplayGluingRows\
    .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v33720/EN.Certificate.ReplayGl\
    uingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v28827/EN.Certificate.\
    ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v33001/EN.Cert\
    ificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v41061\
    /EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove28\
    4 v41353/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove307 v32412/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove327 v44862/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove362 v41046/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove380 v45258/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove397 v38599/EN.Certificate.ReplayGluingRows.Block090.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove411 v44964/EN.Certificate.ReplayGluingRows.Block\
    090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove426 v45332/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove455 v45559/EN.Certificate.Replay\
    GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove476;v20280/EN.Certificat\
    e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove181 v23848/EN.Ce\
    rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove211 v298\
    27/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    229 v33690/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove243 v28781/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove254 v32973/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove267 v41031/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove284 v41318/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove307 v32376/EN.Certificate.ReplayGluingRows.Block090.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove327 v44838/EN.Certificate.ReplayGluingRows.Blo\
    ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove362 v41012/EN.Certificate.ReplayGluing\
    Rows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove380 v45225/EN.Certificate.Repl\
    ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove397 v38539/EN.Certific\
    ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove411 v44942/EN.\
    Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove426 v4\
    5341/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve455 v45545/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove476;v20287/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove181 v23841/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove211 v29836/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove230 v33680/EN.Certificate.ReplayGluingRows.Block090.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v28791/EN.Certificate.ReplayGluingRows.Block090.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v32963/EN.Certificate.ReplayGluingRows.B\
    lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v41001/EN.Certificate.ReplayGlui\
    ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove284 v41276/EN.Certificate.Re\
    playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove307 v32393/EN.Certif\
    icate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove327 v44829/E\
    N.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove362 \
    v41022/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move380 v45183/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove397 v38560/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove411 v44931/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove426 v45316/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove456 v45469/EN.Certificate.ReplayGluingRows.Block090.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove476;v20300/EN.Certificate.ReplayGluingRows.Block09\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove182 v23856/EN.Certificate.ReplayGluingRows\
    .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove212 v29836/EN.Certificate.ReplayGl\
    uingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v33699/EN.Certificate.\
    ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v28815/EN.Cert\
    ificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v32989\
    /EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove26\
    7 v41022/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove284 v41299/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove307 v32386/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove328 v44846/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove363 v41001/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove380 v45206/EN.Certificate.ReplayGluingRows.Block090.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove397 v38569/EN.Certificate.ReplayGluingRows.Block\
    090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove411 v44956/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove426 v45316/EN.Certificate.Replay\
    GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove455 v45532/EN.Certificat\
    e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove476;v20309/EN.Ce\
    rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove181 v238\
    65/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    211 v29853/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove229 v33729/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove243 v28828/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove254 v33002/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove267 v41052/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove284 v41344/EN.Certificate.ReplayGluingRows.Block090.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove307 v32404/EN.Certificate.ReplayGluingRows.Blo\
    ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove327 v44852/EN.Certificate.ReplayGluing\
    Rows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove362 v41065/EN.Certificate.Repl\
    ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove380 v45246/EN.Certific\
    ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove397 v38584/EN.\
    Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove411 v4\
    4943/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve428 v45325/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove456 v45515/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove476"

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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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

end EN.Certificate.ReplayGluingRows.Block090.Rows016From000
end
