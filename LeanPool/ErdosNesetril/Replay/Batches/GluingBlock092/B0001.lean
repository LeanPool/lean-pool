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
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Replay.Keys.P026
public import LeanPool.ErdosNesetril.Replay.Keys.P027
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P059
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Replay.Keys.P066
public import LeanPool.ErdosNesetril.Replay.Keys.P067
public import LeanPool.ErdosNesetril.Replay.Keys.P068
public import LeanPool.ErdosNesetril.Replay.Keys.P069
public import LeanPool.ErdosNesetril.Replay.Keys.P073
public import LeanPool.ErdosNesetril.Replay.Keys.P074
public import LeanPool.ErdosNesetril.Replay.Keys.P075

public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P062

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block092.Rows008From000

open EN.Certificate.ReplayGluingRows.Block092
    EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 012 starting at column 000. -/
noncomputable def Row012From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;v20690 v24026 v30079 v34220 v30079 v34220 v41368 v42001 v35498 v44986 v41650 v4550\
    6 v41650 v45506 v46420 v46594;v20695 v24031 v30089 v34230 v30087 v34228 v41372 v42005 v35503 v\
    44991 v41661 v45512 v41660 v45510 v46423 v46595;v20691 v24018 v30080 v34209 v30068 v34197 v413\
    57 v41979 v35500 v44978 v41652 v45473 v41651 v45460 v46398 v46578;v20692 v24027 v30081 v34221 \
    v30082 v34222 v41369 v41991 v35499 v44968 v41638 v45485 v41653 v45496 v46410 v46585;v10321 v13\
    535 v14668 v14818;v26066 v26176 v29737 v29803 v26288 v26344 v30006 v30049 v33322 v33403 v3616\
    3 v36208 v33360 v33481 v36280 v36335;v10355 v13522 v14650 v14875;v26096 v26206 v29751 v29817 v\
    26312 v26379 v30022 v30065 v33335 v33439 v36164 v36215 v33373 v33517 v36281 v36342;v10367 v135\
    62 v14660 v14850;v26074 v26184 v29742 v29808 v26296 v26352 v30013 v30056 v33314 v33394 v36158 \
    v36202 v33352 v33472 v36275 v36329;v26081 v26191 v29746 v29812 v26301 v26359 v30018 v30061 v33\
    328 v33411 v36163 v36208 v33366 v33489 v36280 v36335;v28444 v31385 v37040 v38809 v33325 v3357\
    1 v41142 v41185 v37208 v40988 v37274 v41058 v40988 v41587 v41260 v41724;v28457 v31398 v37037 v\
    38807 v33329 v33578 v41141 v41184 v37205 v40990 v37295 v41067 v40986 v41586 v41263 v41727;v284\
    60 v31400 v37039 v38815 v33312 v33536 v41134 v41165 v37207 v40991 v37296 v41068 v40981 v41583 \
    v41262 v41726;v28461 v31401 v37042 v38814 v33326 v33553 v41132 v41163 v37210 v40984 v37282 v41\
    053 v40989 v41585 v41257 v41721;v28537 v31415 v37265 v38970 v33340 v33593 v41197 v41288 v4096\
    4 v45139 v42075 v45666 v45114 v45195 v45789 v45841;v28554 v31442 v37274 v38980 v33363 v33649 v\
    41260 v41351 v40957 v45165 v42061 v45681 v45124 v45255 v45810 v45879;v28567 v31467 v37295 v390\
    04 v33367 v33656 v41263 v41354 v40976 v45162 v42080 v45679 v45126 v45261 v45809 v45877;v28570 \
    v31455 v37299 v39009 v33350 v33614 v41218 v41309 v40977 v45149 v42082 v45672 v45121 v45216 v45\
    798 v45850;v28571 v31460 v37300 v39010 v33364 v33631 v41227 v41318 v40979 v45144 v42075 v4566\
    6 v45125 v45225 v45789 v45841;v32590 v37064 v39136 v40944 v37233 v37352 v41245 v41336 v41127 v\
    41921 v42127 v42273 v41245 v41962 v42502 v42661;v32614 v37061 v39153 v40942 v37230 v37373 v412\
    54 v41345 v41135 v41919 v42130 v42272 v41243 v41969 v42501 v42664"

/-- Consecutive entries of Row012From000Witnesses, part 0. -/
noncomputable def Row012From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;v20690/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
    es.P\
    art0001.maskMove201 v24026/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove204 v30079/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove207 v34220/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove208 v30079/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove209 v34220/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove210 v41368/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove212 v42001/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove214 v35498/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove215 v44986/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove218 v4\
    1650/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve221 v45506/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove222 v41650/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove223 v45506/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove224 v46420/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove226 v46594/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove228;v20695/EN.Certificate.ReplayGluingRows.Block092.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove203 v24031/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove206 v30089/EN.Certificate.ReplayGlui\
    ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove207 v34230/EN.Certificate.Re\
    playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove208 v30087/EN.Certif\
    icate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove209 v34228/E\
    N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove210 \
    v41372/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move212 v42005/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove214 v35503/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove217 v44991/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove220 v41661/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove221 v45512/EN.Certificate.ReplayGluingRows.Block092.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove222 v41660/EN.Certificate.ReplayGluingRows.Block09\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove223 v45510/EN.Certificate.ReplayGluingRows\
    .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove224 v46423/EN.Certificate.ReplayGl\
    uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v46595/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove230;v20691/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove203 v24018\
    /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove20\
    6 v30080/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove207 v34209/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove208 v30068/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove209 v34197/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove210 v41357/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove212 v41979/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove214 v35500/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove217 v44978/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove220 v41652/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove221 v45473/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove222 v41651/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove223 v454\
    60/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    224 v46398/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove226 v46578/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove228;v20692/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove202 v24027/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove205 v30081/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove207 v34221/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove208 v30082/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove209 v34222/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove210 v41369/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove212 v41991/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove214 v35499/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove216 v4\
    4968/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve219 v41638/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove221 v45485/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove222 v41653/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove223 v45496/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove224 v46410/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v46585/EN.Certificate.ReplayGluingRows.Block092.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove228;v10321/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove47 v13535/EN.Certificate.ReplayGluin\
    gRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove61 v14668/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v14818/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove169;v26066/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove232 v2\
    6176/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve251 v29737/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove271 v29803/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove291 v26288/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove310 v26344/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove333 v30006/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove351 v30049/EN.Certificate.ReplayGluingRows.Block092.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove388 v33322/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove424 v33403/EN.Certificate.ReplayGlui\
    ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove452 v36163/EN.Certificate.Re\
    playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove478 v36208/EN.Certif\
    icate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove500 v33360/E\
    N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove523 \
    v33481/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move546 v36280/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove566 v36335/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove602;v10355/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove46 v13522/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0000.maskMove62 v14650/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0000.maskMove110 v14875/EN.Certificate.ReplayGluingRows.Block092.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove169;v26096/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove232 v26206/EN.Certificate.ReplayGlui\
    ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v29751/EN.Certificate.Re\
    playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove271 v29817/EN.Certif\
    icate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v26312/E\
    N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove310 \
    v26379/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move333 v30022/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove351 v30065/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove388 v33335/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove423 v33439/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove452 v36164/EN.Certificate.ReplayGluingRows.Block092.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove477 v36215/EN.Certificate.ReplayGluingRows.Block09\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove500 v33373/EN.Certificate.ReplayGluingRows\
    .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove522 v33517/EN.Certificate.ReplayGl\
    uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove546 v36281/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove565 v36342/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove602;v10367\
    /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove4\
    6 v13562/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove62 v14660/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove110 v14850/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0001.maskMove169;v26074/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove232 v26184/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove251 v29742/EN.Certificate.ReplayGluingRows.Block092.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0002.maskMove271 v29808/EN.Certificate.ReplayGluingRows.Block0\
    92.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v26296/EN.Certificate.ReplayGluingRow\
    s.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove310 v26352/EN.Certificate.ReplayG\
    luingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove333 v30013/EN.Certificate\
    .ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove351 v30056/EN.Cer\
    tificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove388 v3331\
    4/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove4\
    24 v33394/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.m\
    askMove452 v36158/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0003.maskMove478 v36202/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0003.maskMove500 v33352/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0004.maskMove523 v33472/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0004.maskMove546 v36275/EN.Certificate.ReplayGluingRows.Block092.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0004.maskMove566 v36329/EN.Certificate.ReplayGluingRows.Bloc\
    k092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove602;v26081/EN.Certificate.ReplayGluingR\
    ows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove232 v26191/EN.Certificate.Repla\
    yGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v29746/EN.Certifica\
    te.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove271 v29812/EN.C\
    ertificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v26\
    301/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMov\
    e310 v26359/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002\
    .maskMove333 v30018/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0002.maskMove351 v30061/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0003.maskMove388 v33328/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0003.maskMove424 v33411/EN.Certificate.ReplayGluingRows.Block092.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0003.maskMove452 v36163/EN.Certificate.ReplayGluingRows.Block092.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove480 v36208/EN.Certificate.ReplayGluingRows.Bl\
    ock092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove501 v33366/EN.Certificate.ReplayGluin\
    gRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove523 v33489/EN.Certificate.Rep\
    layGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove546 v36280/EN.Certifi\
    cate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove568 v36335/EN\
    .Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove603;v\
    28444/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
    ove233 v31385/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove252 v37040/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0002.maskMove272 v38809/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0002.maskMove293 v33325/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0002.maskMove312 v33571/EN.Certificate.ReplayGluingRows.Block092.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0002.maskMove334 v41142/EN.Certificate.ReplayGluingRows.Block092\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove353 v41185/EN.Certificate.ReplayGluingRows.\
    Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove391 v37208/EN.Certificate.ReplayGlu\
    ingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove425 v40988/EN.Certificate.R\
    eplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v37274/EN.Certi\
    ficate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove481 v41058/\
    EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove50\
    2 v40988/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove524 v41587/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove548 v41260/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove569 v41724/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove604;v28457/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove233 v31398/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v37037/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove273 v38807/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove293 v33329/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove312 v33578/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove334 v41141/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove354 v411\
    84/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    391 v37205/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove425 v40990/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove453 v37295/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove481 v41067/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove502 v40986/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove524 v41586/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove547 v41263/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove569 v41727/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove604"

/-- Consecutive entries of Row012From000Witnesses, part 1. -/
noncomputable def Row012From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v28460/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove233 v31400/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v37039/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v3\
    8815/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve293 v33312/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove313 v33536/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove334 v41134/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove353 v41165/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove390 v37207/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove425 v40991/EN.Certificate.ReplayGluingRows.Block092.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove454 v37296/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove481 v41068/EN.Certificate.ReplayGlui\
    ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove502 v40981/EN.Certificate.Re\
    playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove524 v41583/EN.Certif\
    icate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove547 v41262/E\
    N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove569 \
    v41726/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move604;v28461/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove233 v31401/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove252 v37042/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove274 v38814/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove293 v33326/EN.Certificate.ReplayGluingRows.Block092.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove313 v33553/EN.Certificate.ReplayGluingRows.Block09\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove334 v41132/EN.Certificate.ReplayGluingRows\
    .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove354 v41163/EN.Certificate.ReplayGl\
    uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove391 v37210/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove425 v40984/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v37282\
    /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove48\
    1 v41053/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove502 v40989/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove524 v41585/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove548 v41257/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove569 v41721/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove604;v28537/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v31415/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v37265/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove276 v38970/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v33340/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v33593/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove335 v411\
    97/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    357 v41288/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove392 v40964/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove430 v45139/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove455 v42075/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove483 v45666/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove503 v45114/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove527 v45195/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove549 v45789/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove571 v45841/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove605;v28554/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v31442/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v3\
    7274/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve276 v38980/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove294 v33363/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove314 v33649/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove335 v41260/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove357 v41351/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove392 v40957/EN.Certificate.ReplayGluingRows.Block092.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v45165/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove456 v42061/EN.Certificate.ReplayGlui\
    ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove482 v45681/EN.Certificate.Re\
    playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove503 v45124/EN.Certif\
    icate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove526 v45255/E\
    N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove549 \
    v45810/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move570 v45879/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove605;v28567/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove234 v31467/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove254 v37295/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove276 v39004/EN.Certificate.ReplayGluingRows.Block092.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v33367/EN.Certificate.ReplayGluingRows.Block09\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v33656/EN.Certificate.ReplayGluingRows\
    .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove335 v41263/EN.Certificate.ReplayGl\
    uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove357 v41354/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove392 v40976/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v45162\
    /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove45\
    6 v42080/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove482 v45679/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove503 v45126/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove526 v45261/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove549 v45809/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove570 v45877/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove605;v28570/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v31455/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v37299/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove276 v39009/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v33350/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove315 v336\
    14/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    335 v41218/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove357 v41309/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove392 v40977/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove429 v45149/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove455 v42082/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove482 v45672/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove503 v45121/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove529 v45216/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove549 v45798/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove571 v45850/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove605;v28571/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v3\
    1460/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve254 v37300/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove276 v39010/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove294 v33364/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove315 v33631/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove335 v41227/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove357 v41318/EN.Certificate.ReplayGluingRows.Block092.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove392 v40979/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove430 v45144/EN.Certificate.ReplayGlui\
    ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove456 v42075/EN.Certificate.Re\
    playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove484 v45666/EN.Certif\
    icate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove504 v45125/E\
    N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove529 \
    v45225/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move549 v45789/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove572 v45841/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove606;v32590/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove235 v37064/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove256 v39136/EN.Certificate.ReplayGluingRows.Block092.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove277 v40944/EN.Certificate.ReplayGluingRows.Block09\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove296 v37233/EN.Certificate.ReplayGluingRows\
    .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove316 v37352/EN.Certificate.ReplayGl\
    uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove336 v41245/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove358 v41336/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove393 v41127\
    /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove43\
    1 v41921/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove457 v42127/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove485 v42273/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove506 v41245/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove532 v41962/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove550 v42502/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove573 v42661/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove607;v32614/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v37061/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v39153/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove277 v40942/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 v372\
    30/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    316 v37373/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove336 v41254/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove358 v41345/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove393 v41135/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove431 v41919/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove457 v42130/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove485 v42272/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove505 v41243/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove532 v41969/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove550 v42501/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove573 v42664/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove607"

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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
    ";;;;;;;;;;;;;v20719 v24052 v30141 v34282 v30141 v34282 v41400 v42027 v35532 v45010 v4172\
      6 v45542 v41726 v45542 v46443 v46595;v20703 v24025 v30097 v34217 v30078 v34207 v41366 v4\
      1986 v35519 v44985 v41681 v45477 v41672 v45466 v46404 v46580;v20709 v24038 v30106 v3423\
      8 v30116 v34249 v41382 v41998 v35511 v44975 v41648 v45489 v41691 v45502 v46416 v46590;v1\
      0342 v13547 v14676 v14804;v26068 v26178 v29720 v29786 v26290 v26342 v30003 v30046 v3332\
      0 v33401 v36146 v36185 v33358 v33479 v36258 v36305;v10360 v13555 v14655 v14824;v26098 v2\
      6208 v29724 v29790 v26313 v26374 v30007 v30050 v33332 v33436 v36147 v36188 v33370 v3351\
      4 v36259 v36308;v10381 v13613 v14660 v14799;v26076 v26186 v29721 v29787 v26296 v26350 v3\
      0002 v30045 v33312 v33392 v36145 v36184 v33350 v33470 v36257 v36304;v26083 v26193 v2972\
      2 v29788 v26301 v26357 v30004 v30047 v33326 v33409 v36146 v36185 v33364 v33487 v36258 v3\
      6305;v28449 v31390 v37041 v38812 v33328 v33573 v41140 v41177 v37209 v40959 v37273 v4101\
      0 v40979 v41555 v41240 v41659;v28462 v31402 v37038 v38813 v33332 v33580 v41139 v41179 v3\
      7206 v40960 v37289 v41013 v40978 v41557 v41242 v41661;v28474 v31402 v37044 v38828 v3331\
      4 v33538 v41129 v41160 v37207 v40960 v37290 v41014 v40977 v41556 v41241 v41660;v28476 v3\
      1405 v37046 v38829 v33328 v33555 v41130 v41161 v37210 v40958 v37281 v41009 v40979 v4155\
      4 v41239 v41658;v28542 v31417 v37267 v38973 v33342 v33595 v41192 v41283 v40968 v45138 v4\
      2078 v45656 v45115 v45194 v45787 v45839;v28559 v31444 v37276 v38983 v33366 v33651 v4124\
      6 v41337 v40959 v45170 v42062 v45661 v45125 v45254 v45804 v45872;v28572 v31469 v37297 v3\
      9007 v33370 v33658 v41248 v41339 v40978 v45164 v42081 v45659 v45127 v45260 v45803 v45870\
      \x3bv28584 v31457 v37308 v39024 v33352 v33616 v41213 v41304 v40981 v45148 v42084 v45657 \
      v45121 v45215 v45796 v45848;v28586 v31462 v37309 v39025 v33366 v33633 v41222 v41313 v409\
      89 v45146 v42078 v45656 v45125 v45224 v45787 v45839;v32595 v37065 v39140 v40919 v37234 v\
      37351 v41192 v41283 v41130 v41918 v42100 v42235 v41239 v41961 v42464 v42584;v32619 v3706\
      2 v39157 v40917 v37231 v37367 v41194 v41285 v41138 v41917 v42098 v42233 v41237 v41967 v4\
      2466 v42586"

/-- Consecutive entries of Row013From000Witnesses, part 0. -/
noncomputable def Row013From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;v20719/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMo\
    ves.\
    Part0001.maskMove201 v24052/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove204 v30141/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove207 v34282/EN.Certificate.ReplayGluingRows.Block092.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0001.maskMove208 v30141/EN.Certificate.ReplayGluingRows.Block092.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove209 v34282/EN.Certificate.ReplayGluingRows.Bl\
    ock092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove210 v41400/EN.Certificate.ReplayGluin\
    gRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove212 v42027/EN.Certificate.Rep\
    layGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove214 v35532/EN.Certifi\
    cate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove215 v45010/EN\
    .Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove218 v\
    41726/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
    ove221 v45542/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove222 v41726/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0001.maskMove223 v45542/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0001.maskMove224 v46443/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove226 v46595/EN.Certificate.ReplayGluingRows.Block092.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove231;v20703/EN.Certificate.ReplayGluingRows.Block092\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove203 v24025/EN.Certificate.ReplayGluingRows.\
    Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove206 v30097/EN.Certificate.ReplayGlu\
    ingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove207 v34217/EN.Certificate.R\
    eplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove208 v30078/EN.Certi\
    ficate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove209 v34207/\
    EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove21\
    0 v41366/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove212 v41986/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove214 v35519/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove217 v44985/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove220 v41681/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove221 v45477/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove222 v41672/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove223 v45466/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove224 v46404/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v46580/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove230;v20709/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove202 v240\
    38/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    205 v30106/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove207 v34238/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove208 v30116/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove209 v34249/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove210 v41382/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove212 v41998/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove214 v35511/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove216 v44975/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove219 v41648/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove221 v45489/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove222 v41691/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove223 v4\
    5502/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve224 v46416/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove226 v46590/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove228;v10342/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove47 v13547/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove61 v14676/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove112 v14804/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove170;v26068/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove232 v26178/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v29720/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove271 v29786/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v26290/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove310 v2\
    6342/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve333 v30003/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove352 v30046/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove389 v33320/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove424 v33401/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove452 v36146/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove477 v36185/EN.Certificate.ReplayGluingRows.Block092.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove500 v33358/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove523 v33479/EN.Certificate.ReplayGlui\
    ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove546 v36258/EN.Certificate.Re\
    playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove565 v36305/EN.Certif\
    icate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove602;v10360/E\
    N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove46 v\
    13555/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove62 v14655/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove112 v14824/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove170;v26098/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove232 v26208/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove251 v29724/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove271 v29790/EN.Certificate.ReplayGluingRows.Block092.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v26313/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove311 v26374/EN.Certificate.ReplayGlui\
    ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove333 v30007/EN.Certificate.Re\
    playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove352 v30050/EN.Certif\
    icate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v33332/E\
    N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove423 \
    v33436/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move452 v36147/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove477 v36188/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove500 v33370/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove522 v33514/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove546 v36259/EN.Certificate.ReplayGluingRows.Block092.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove565 v36308/EN.Certificate.ReplayGluingRows.Block09\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove602;v10381/EN.Certificate.ReplayGluingRows\
    .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove46 v13613/EN.Certificate.ReplayGlu\
    ingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove61 v14660/EN.Certificate.Re\
    playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove112 v14799/EN.Certif\
    icate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove170;v26076/E\
    N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove232 \
    v26186/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move251 v29721/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove271 v29787/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove291 v26296/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove311 v26350/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove333 v30002/EN.Certificate.ReplayGluingRows.Block092.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove352 v30045/EN.Certificate.ReplayGluingRows.Block09\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v33312/EN.Certificate.ReplayGluingRows\
    .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove424 v33392/EN.Certificate.ReplayGl\
    uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove452 v36145/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove477 v36184/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove500 v33350\
    /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove52\
    3 v33470/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove546 v36257/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove565 v36304/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove602;v26083/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove232 v26193/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove251 v29722/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove271 v29788/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v26301/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove311 v26357/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove333 v30004/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove352 v30047/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v333\
    26/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    424 v33409/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove452 v36146/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove479 v36185/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove501 v33364/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove523 v33487/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove546 v36258/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove567 v36305/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove603;v28449/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove233 v31390/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v37041/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v38812/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove292 v3\
    3328/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve312 v33573/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove334 v41140/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove355 v41177/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove390 v37209/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove427 v40959/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v37273/EN.Certificate.ReplayGluingRows.Block092.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove481 v41010/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove502 v40979/EN.Certificate.ReplayGlui\
    ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove524 v41555/EN.Certificate.Re\
    playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove548 v41240/EN.Certif\
    icate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove569 v41659/E\
    N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove604;\
    v28462/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move233 v31402/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove252 v37038/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove274 v38813/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove293 v33332/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove312 v33580/EN.Certificate.ReplayGluingRows.Block092.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove334 v41139/EN.Certificate.ReplayGluingRows.Block09\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove355 v41179/EN.Certificate.ReplayGluingRows\
    .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove390 v37206/EN.Certificate.ReplayGl\
    uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove427 v40960/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v37289/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove481 v41013\
    /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove50\
    2 v40978/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove524 v41557/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove548 v41242/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove569 v41661/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove604;v28474/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove233 v31402/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v37044/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v38828/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove292 v33314/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove313 v33538/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove334 v41129/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove353 v411\
    60/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    390 v37207/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove427 v40960/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove454 v37290/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove481 v41014/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove502 v40977/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove524 v41556/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove548 v41241/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove569 v41660/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove604"

/-- Consecutive entries of Row013From000Witnesses, part 1. -/
noncomputable def Row013From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v28476/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove233 v31405/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v37046/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v3\
    8829/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve292 v33328/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove313 v33555/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove334 v41130/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove354 v41161/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove391 v37210/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove427 v40958/EN.Certificate.ReplayGluingRows.Block092.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v37281/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove481 v41009/EN.Certificate.ReplayGlui\
    ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove502 v40979/EN.Certificate.Re\
    playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove525 v41554/EN.Certif\
    icate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove548 v41239/E\
    N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove569 \
    v41658/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move604;v28542/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove234 v31417/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove254 v37267/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove276 v38973/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove294 v33342/EN.Certificate.ReplayGluingRows.Block092.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v33595/EN.Certificate.ReplayGluingRows.Block09\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove335 v41192/EN.Certificate.ReplayGluingRows\
    .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove357 v41283/EN.Certificate.ReplayGl\
    uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove392 v40968/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove430 v45138/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove455 v42078\
    /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove48\
    3 v45656/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove503 v45115/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove529 v45194/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove549 v45787/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove571 v45839/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove605;v28559/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v31444/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v37276/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove276 v38983/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v33366/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v33651/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove335 v412\
    46/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    357 v41337/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove392 v40959/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove429 v45170/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove456 v42062/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove482 v45661/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove503 v45125/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove526 v45254/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove549 v45804/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove570 v45872/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove605;v28572/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v31469/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v3\
    7297/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve276 v39007/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove294 v33370/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove314 v33658/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove335 v41248/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove357 v41339/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove392 v40978/EN.Certificate.ReplayGluingRows.Block092.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v45164/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove456 v42081/EN.Certificate.ReplayGlui\
    ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove482 v45659/EN.Certificate.Re\
    playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove503 v45127/EN.Certif\
    icate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove528 v45260/E\
    N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove549 \
    v45803/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move570 v45870/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove605;v28584/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove234 v31457/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove254 v37308/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove276 v39024/EN.Certificate.ReplayGluingRows.Block092.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v33352/EN.Certificate.ReplayGluingRows.Block09\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove315 v33616/EN.Certificate.ReplayGluingRows\
    .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove335 v41213/EN.Certificate.ReplayGl\
    uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove357 v41304/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove392 v40981/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v45148\
    /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove45\
    5 v42084/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove482 v45657/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove503 v45121/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove531 v45215/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove549 v45796/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove571 v45848/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove605;v28586/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v31462/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v37309/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove276 v39025/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v33366/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove315 v336\
    33/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    335 v41222/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove357 v41313/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove392 v40989/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove429 v45146/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove456 v42078/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove484 v45656/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove504 v45125/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove531 v45224/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove549 v45787/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove572 v45839/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove606;v32595/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v3\
    7065/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve256 v39140/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove277 v40919/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove295 v37234/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove318 v37351/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove336 v41192/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove358 v41283/EN.Certificate.ReplayGluingRows.Block092.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove393 v41130/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove431 v41918/EN.Certificate.ReplayGlui\
    ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove458 v42100/EN.Certificate.Re\
    playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove486 v42235/EN.Certif\
    icate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove505 v41239/E\
    N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove532 \
    v41961/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move550 v42464/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove574 v42584/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove607;v32619/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove235 v37062/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove255 v39157/EN.Certificate.ReplayGluingRows.Block092.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove277 v40917/EN.Certificate.ReplayGluingRows.Block09\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 v37231/EN.Certificate.ReplayGluingRows\
    .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 v37367/EN.Certificate.ReplayGl\
    uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove336 v41194/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove358 v41285/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove393 v41138\
    /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove43\
    4 v41917/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove458 v42098/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove486 v42233/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove505 v41237/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove532 v41967/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove550 v42466/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove574 v42586/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove607"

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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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

end EN.Certificate.ReplayGluingRows.Block092.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block092.Rows008From000

open EN.Certificate.ReplayGluingRows.Block092
    EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 014 starting at column 000. -/
noncomputable def Row014From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;v20697 v24017 v30069 v34196 v30069 v34196 v41356 v41976 v35514 v44977 v4166\
      3 v45457 v41663 v45457 v46395 v46575;v20698 v24019 v30070 v34198 v30092 v34211 v41359 v4\
      1978 v35507 v44967 v41639 v45458 v41674 v45472 v46397 v46577;v10328 v13487 v14669 v14757\
      \x3bv26064 v26174 v29703 v29769 v26286 v26340 v29994 v30037 v33319 v33400 v36144 v36178 \
      v33357 v33478 v36256 v36297;v10361 v13468 v14657 v14778;v26087 v26197 v29707 v29773 v263\
      05 v26365 v29998 v30041 v33332 v33433 v36147 v36181 v33370 v33511 v36259 v36300;v10394 v\
      13515 v14674 v14750;v26072 v26182 v29704 v29770 v26294 v26348 v29993 v30036 v33311 v3339\
      1 v36143 v36177 v33349 v33469 v36255 v36296;v26079 v26189 v29705 v29771 v26299 v26355 v2\
      9995 v30038 v33325 v33408 v36144 v36178 v33363 v33486 v36256 v36297;v28445 v31384 v3704\
      1 v38800 v33326 v33570 v41140 v41173 v37211 v40966 v37276 v41020 v40989 v41573 v41246 v4\
      1680;v28458 v31392 v37038 v38797 v33330 v33575 v41139 v41171 v37214 v40969 v37297 v4102\
      3 v40987 v41575 v41248 v41682;v28465 v31395 v37050 v38806 v33311 v33535 v41128 v41159 v3\
      7219 v40970 v37302 v41024 v40983 v41574 v41247 v41681;v28466 v31396 v37048 v38805 v3332\
      5 v33552 v41127 v41158 v37217 v40965 v37284 v41019 v40988 v41572 v41245 v41679;v28538 v3\
      1414 v37264 v38969 v33340 v33592 v41191 v41282 v40966 v45137 v42076 v45638 v45114 v4519\
      3 v45784 v45836;v28555 v31441 v37273 v38979 v33364 v33648 v41240 v41331 v40959 v45156 v4\
      2062 v45643 v45125 v45253 v45804 v45859;v28568 v31464 v37289 v38997 v33368 v33653 v4124\
      2 v41333 v40978 v45152 v42081 v45641 v45127 v45258 v45803 v45857;v28575 v31454 v37293 v3\
      9002 v33349 v33613 v41212 v41303 v40983 v45147 v42086 v45639 v45120 v45214 v45794 v45846\
      \x3bv28576 v31459 v37294 v39003 v33363 v33630 v41221 v41312 v40988 v45142 v42076 v45638 \
      v45124 v45223 v45784 v45836;v32591 v37067 v39137 v40927 v37236 v37354 v41203 v41294 v411\
      32 v41922 v42122 v42250 v41257 v41964 v42484 v42607;v32615 v37069 v39154 v40929 v37239 v\
      37375 v41205 v41296 v41139 v41923 v42120 v42252 v41248 v41971 v42486 v42609"

/-- Consecutive entries of Row014From000Witnesses, part 0. -/
noncomputable def Row014From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;v20697/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves\
    .Part0001.maskMove201 v24017/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove204 v30069/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove207 v34196/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove208 v30069/EN.Certificate.ReplayGluingRows.Block092.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove209 v34196/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove210 v41356/EN.Certificate.ReplayGlui\
    ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove212 v41976/EN.Certificate.Re\
    playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove214 v35514/EN.Certif\
    icate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove215 v44977/E\
    N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove218 \
    v41663/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move221 v45457/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove222 v41663/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove223 v45457/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove224 v46395/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove226 v46575/EN.Certificate.ReplayGluingRows.Block092.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove228;v20698/EN.Certificate.ReplayGluingRows.Block09\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove202 v24019/EN.Certificate.ReplayGluingRows\
    .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove205 v30070/EN.Certificate.ReplayGl\
    uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove207 v34198/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove208 v30092/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove209 v34211\
    /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove21\
    0 v41359/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove211 v41978/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove213 v35507/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove216 v44967/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove219 v41639/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove221 v45458/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove222 v41674/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove223 v45472/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove224 v46397/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove225 v46577/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove227;v10328/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove47 v1348\
    7/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove6\
    2 v14669/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove113 v14757/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove170;v26064/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove232 v26174/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove251 v29703/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove271 v29769/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v26286/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove310 v26340/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove333 v29994/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove352 v30037/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v33319/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove424 v334\
    00/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    452 v36144/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove478 v36178/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove500 v33357/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove523 v33478/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove546 v36256/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove566 v36297/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove602;v10361/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove47 v13468/EN.Certificate.ReplayGluingR\
    ows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove62 v14657/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove111 v14778/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove170;v26087/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove232 v261\
    97/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    251 v29707/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove271 v29773/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove291 v26305/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove310 v26365/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove333 v29998/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove352 v30041/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v33332/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove424 v33433/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove452 v36147/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove478 v36181/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove500 v33370/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove523 v3\
    3511/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve546 v36259/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove566 v36300/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove602;v10394/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove47 v13515/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove62 v14674/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove115 v14750/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove170;v26072/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove232 v26182/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v29704/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove271 v29770/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v26294/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove311 v2\
    6348/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve333 v29993/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove352 v30036/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove389 v33311/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove424 v33391/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove452 v36143/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove478 v36177/EN.Certificate.ReplayGluingRows.Block092.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove500 v33349/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove523 v33469/EN.Certificate.ReplayGlui\
    ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove546 v36255/EN.Certificate.Re\
    playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove566 v36296/EN.Certif\
    icate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove602;v26079/E\
    N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove232 \
    v26189/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move251 v29705/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove271 v29771/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove291 v26299/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove311 v26355/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove333 v29995/EN.Certificate.ReplayGluingRows.Block092.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove352 v30038/EN.Certificate.ReplayGluingRows.Block09\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v33325/EN.Certificate.ReplayGluingRows\
    .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove424 v33408/EN.Certificate.ReplayGl\
    uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove452 v36144/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove480 v36178/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove501 v33363\
    /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove52\
    3 v33486/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove546 v36256/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove568 v36297/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove603;v28445/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove233 v31384/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove252 v37041/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v38800/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove293 v33326/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove312 v33570/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove334 v41140/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove354 v41173/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove391 v372\
    11/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    426 v40966/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove453 v37276/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove481 v41020/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove502 v40989/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove525 v41573/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove548 v41246/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove569 v41680/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove604;v28458/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove233 v31392/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v37038/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove273 v38797/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove293 v3\
    3330/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve313 v33575/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove334 v41139/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove354 v41171/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove391 v37214/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove425 v40969/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v37297/EN.Certificate.ReplayGluingRows.Block092.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove481 v41023/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove502 v40987/EN.Certificate.ReplayGlui\
    ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove525 v41575/EN.Certificate.Re\
    playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove548 v41248/EN.Certif\
    icate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove569 v41682/E\
    N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove604;\
    v28465/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move233 v31395/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove252 v37050/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove273 v38806/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove293 v33311/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove313 v33535/EN.Certificate.ReplayGluingRows.Block092.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove334 v41128/EN.Certificate.ReplayGluingRows.Block09\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove353 v41159/EN.Certificate.ReplayGluingRows\
    .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove390 v37219/EN.Certificate.ReplayGl\
    uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove427 v40970/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v37302/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove481 v41024\
    /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove50\
    2 v40983/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove524 v41574/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove548 v41247/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove569 v41681/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove604;v28466/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove233 v31396/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v37048/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove273 v38805/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove293 v33325/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove313 v33552/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove334 v41127/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove354 v411\
    58/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    391 v37217/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove428 v40965/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove453 v37284/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove481 v41019/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove502 v40988/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove525 v41572/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove548 v41245/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove569 v41679/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove604"

/-- Consecutive entries of Row014From000Witnesses, part 1. -/
noncomputable def Row014From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v28538/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v31414/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v37264/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove276 v3\
    8969/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve294 v33340/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove315 v33592/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove335 v41191/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove357 v41282/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove392 v40966/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove430 v45137/EN.Certificate.ReplayGluingRows.Block092.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove455 v42076/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove483 v45638/EN.Certificate.ReplayGlui\
    ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove503 v45114/EN.Certificate.Re\
    playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove529 v45193/EN.Certif\
    icate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove549 v45784/E\
    N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove571 \
    v45836/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move605;v28555/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove234 v31441/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove254 v37273/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove276 v38979/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove294 v33364/EN.Certificate.ReplayGluingRows.Block092.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v33648/EN.Certificate.ReplayGluingRows.Block09\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove335 v41240/EN.Certificate.ReplayGluingRows\
    .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove357 v41331/EN.Certificate.ReplayGl\
    uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove392 v40959/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove430 v45156/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove456 v42062\
    /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove48\
    3 v45643/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove503 v45125/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove527 v45253/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove549 v45804/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove571 v45859/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove605;v28568/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v31464/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v37289/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove276 v38997/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v33368/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v33653/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove335 v412\
    42/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    357 v41333/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove392 v40978/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove430 v45152/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove456 v42081/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove483 v45641/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove503 v45127/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove529 v45258/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove549 v45803/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove571 v45857/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove605;v28575/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v31454/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v3\
    7293/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve276 v39002/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove294 v33349/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove315 v33613/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove335 v41212/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove357 v41303/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove392 v40983/EN.Certificate.ReplayGluingRows.Block092.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v45147/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove455 v42086/EN.Certificate.ReplayGlui\
    ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove483 v45639/EN.Certificate.Re\
    playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove503 v45120/EN.Certif\
    icate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove531 v45214/E\
    N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove549 \
    v45794/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move571 v45846/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove605;v28576/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove234 v31459/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove254 v37294/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove276 v39003/EN.Certificate.ReplayGluingRows.Block092.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v33363/EN.Certificate.ReplayGluingRows.Block09\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove315 v33630/EN.Certificate.ReplayGluingRows\
    .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove335 v41221/EN.Certificate.ReplayGl\
    uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove357 v41312/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove392 v40988/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove430 v45142\
    /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove45\
    6 v42076/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove484 v45638/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove504 v45124/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove531 v45223/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove549 v45784/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove572 v45836/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove606;v32591/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v37067/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 v39137/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove277 v40927/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove296 v37236/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove317 v373\
    54/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    336 v41203/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove358 v41294/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove393 v41132/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove431 v41922/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove461 v42122/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove486 v42250/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove506 v41257/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove532 v41964/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove550 v42484/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove574 v42607/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove607;v32615/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v3\
    7069/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve255 v39154/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove277 v40929/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove296 v37239/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove316 v37375/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove336 v41205/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove358 v41296/EN.Certificate.ReplayGluingRows.Block092.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove393 v41139/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove431 v41923/EN.Certificate.ReplayGlui\
    ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove461 v42120/EN.Certificate.Re\
    playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove486 v42252/EN.Certif\
    icate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove506 v41248/E\
    N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove532 \
    v41971/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move551 v42486/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove574 v42609/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove607"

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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
    ";;;;;;;;;;;;;;;v20705 v24033 v30101 v34232 v30101 v34232 v41375 v41990 v35506 v44969 v416\
      41 v45484 v41641 v45484 v46409 v46584;v10335 v13540 v14673 v14811;v26065 v26175 v29736 v\
      29802 v26287 v26343 v30005 v30048 v33309 v33397 v36157 v36205 v33347 v33475 v36274 v3633\
      2;v10368 v13529 v14663 v14868;v26092 v26202 v29749 v29815 v26308 v26377 v30021 v30064 v3\
      3314 v33418 v36158 v36211 v33352 v33496 v36275 v36338;v10407 v13595 v14682 v14843;v2607\
      3 v26183 v29741 v29807 v26295 v26351 v30012 v30055 v33308 v33388 v36156 v36200 v33346 v3\
      3466 v36273 v36327;v26080 v26190 v29745 v29811 v26300 v26358 v30017 v30060 v33310 v3340\
      5 v36157 v36205 v33348 v33483 v36274 v36332;v28446 v31386 v37042 v38810 v33327 v33572 v4\
      1132 v41183 v37212 v40983 v37278 v41056 v40975 v41581 v41216 v41710;v28459 v31399 v3703\
      9 v38808 v33331 v33579 v41134 v41181 v37213 v40985 v37299 v41062 v40974 v41579 v41218 v4\
      1712;v28469 v31401 v37054 v38822 v33313 v33537 v41133 v41164 v37218 v40984 v37304 v4106\
      3 v40973 v41578 v41217 v41711;v28470 v31404 v37053 v38821 v33327 v33554 v41131 v41162 v3\
      7218 v40982 v37286 v41051 v40975 v41580 v41215 v41709;v28539 v31416 v37266 v38971 v3334\
      1 v33594 v41196 v41287 v40965 v45133 v42077 v45665 v45112 v45189 v45788 v45840;v28556 v3\
      1443 v37275 v38981 v33365 v33650 v41259 v41350 v40958 v45161 v42063 v45678 v45119 v4523\
      7 v45799 v45876;v28569 v31468 v37296 v39005 v33369 v33657 v41262 v41353 v40977 v45159 v4\
      2082 v45676 v45121 v45240 v45798 v45874;v28579 v31456 v37304 v39015 v33351 v33615 v4121\
      7 v41308 v40982 v45143 v42088 v45671 v45118 v45210 v45797 v45849;v28580 v31461 v37305 v3\
      9016 v33365 v33632 v41226 v41317 v40984 v45143 v42077 v45665 v45119 v45219 v45788 v45840\
      \x3bv32592 v37068 v39138 v40946 v37237 v37356 v41247 v41338 v41131 v41910 v42129 v42262 \
      v41215 v41935 v42493 v42641;v32616 v37070 v39155 v40947 v37238 v37377 v41256 v41347 v411\
      29 v41912 v42128 v42264 v41213 v41937 v42491 v42643"

/-- Consecutive entries of Row015From000Witnesses, part 0. -/
noncomputable def Row015From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;;v20705/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mask\
    Move\
    s.Part0001.maskMove201 v24033/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0001.maskMove204 v30101/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove207 v34232/EN.Certificate.ReplayGluingRows.Block092.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove208 v30101/EN.Certificate.ReplayGluingRows.Block092\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove209 v34232/EN.Certificate.ReplayGluingRows.\
    Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove210 v41375/EN.Certificate.ReplayGlu\
    ingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove212 v41990/EN.Certificate.R\
    eplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove214 v35506/EN.Certi\
    ficate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove215 v44969/\
    EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove21\
    8 v41641/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove221 v45484/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove222 v41641/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove223 v45484/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove224 v46409/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove226 v46584/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove228;v10335/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove47 v13540/EN.Certificate.ReplayGluingRow\
    s.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove61 v14673/EN.Certificate.ReplayGl\
    uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v14811/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove169;v26065/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove232 v26175\
    /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove25\
    1 v29736/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove271 v29802/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove291 v26287/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove310 v26343/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove333 v30005/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove351 v30048/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove388 v33309/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove423 v33397/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove452 v36157/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove477 v36205/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove500 v33347/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove522 v334\
    75/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    546 v36274/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove565 v36332/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove602;v10368/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove47 v13529/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove62 v14663/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove111 v14868/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove169;v26092/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove232 v26202/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v29749/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove271 v29815/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v26308/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove310 v263\
    77/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    333 v30021/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove351 v30064/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove388 v33314/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove423 v33418/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove452 v36158/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove477 v36211/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove500 v33352/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove522 v33496/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove546 v36275/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove565 v36338/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove602;v10407/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove46 v13\
    595/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
    e62 v14682/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove112 v14843/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove169;v26073/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove232 v26183/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove251 v29741/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove271 v29807/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v26295/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove310 v26351/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove333 v30012/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove351 v30055/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove388 v33308/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove423 v3\
    3388/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve452 v36156/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove477 v36200/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove500 v33346/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove522 v33466/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove546 v36273/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove565 v36327/EN.Certificate.ReplayGluingRows.Block092.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove602;v26080/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove232 v26190/EN.Certificate.ReplayGlui\
    ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v29745/EN.Certificate.Re\
    playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove271 v29811/EN.Certif\
    icate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v26300/E\
    N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove310 \
    v26358/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move333 v30017/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove351 v30060/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove388 v33310/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove423 v33405/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove452 v36157/EN.Certificate.ReplayGluingRows.Block092.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove479 v36205/EN.Certificate.ReplayGluingRows.Block09\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove501 v33348/EN.Certificate.ReplayGluingRows\
    .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove522 v33483/EN.Certificate.ReplayGl\
    uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove546 v36274/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove567 v36332/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove603;v28446\
    /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove23\
    3 v31386/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove252 v37042/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove272 v38810/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove292 v33327/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove312 v33572/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove334 v41132/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove356 v41183/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove391 v37212/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove426 v40983/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove454 v37278/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove481 v41056/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove502 v409\
    75/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    524 v41581/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove547 v41216/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove569 v41710/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove604;v28459/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove233 v31399/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove252 v37039/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove273 v38808/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove293 v33331/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove312 v33579/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove334 v41134/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove356 v41181/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove391 v3\
    7213/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve425 v40985/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove454 v37299/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove481 v41062/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove502 v40974/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove524 v41579/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove547 v41218/EN.Certificate.ReplayGluingRows.Block092.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove569 v41712/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove604;v28469/EN.Certificate.ReplayGlui\
    ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove233 v31401/EN.Certificate.Re\
    playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v37054/EN.Certif\
    icate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove273 v38822/E\
    N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove293 \
    v33313/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move313 v33537/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove334 v41133/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove353 v41164/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove390 v37218/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove427 v40984/EN.Certificate.ReplayGluingRows.Block092.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove454 v37304/EN.Certificate.ReplayGluingRows.Block09\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove481 v41063/EN.Certificate.ReplayGluingRows\
    .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove502 v40973/EN.Certificate.ReplayGl\
    uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove524 v41578/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove547 v41217/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove569 v41711\
    /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove60\
    4;v28470/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove233 v31404/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove252 v37053/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove273 v38821/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove293 v33327/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove313 v33554/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove334 v41131/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove354 v41162/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove391 v37218/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove426 v40982/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove454 v37286/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove481 v410\
    51/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    502 v40975/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove525 v41580/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove547 v41215/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove569 v41709/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove604;v28539/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove234 v31416/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v37266/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove276 v38971/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v33341/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v33594/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove335 v41196/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove357 v4\
    1287/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve392 v40965/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove430 v45133/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove455 v42077/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove483 v45665/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove503 v45112/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove529 v45189/EN.Certificate.ReplayGluingRows.Block092.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove549 v45788/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove571 v45840/EN.Certificate.ReplayGlui\
    ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove605"

/-- Consecutive entries of Row015From000Witnesses, part 1. -/
noncomputable def Row015From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v28556/EN.Certificate.Re\
    playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v31443/EN.Certif\
    icate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v37275/E\
    N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove276 \
    v38981/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move294 v33365/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove314 v33650/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove335 v41259/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove357 v41350/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove392 v40958/EN.Certificate.ReplayGluingRows.Block092.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove430 v45161/EN.Certificate.ReplayGluingRows.Block09\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove455 v42063/EN.Certificate.ReplayGluingRows\
    .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove483 v45678/EN.Certificate.ReplayGl\
    uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove503 v45119/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove528 v45237/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove549 v45799\
    /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove57\
    0 v45876/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove605;v28569/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove234 v31468/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove254 v37296/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove276 v39005/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove294 v33369/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v33657/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove335 v41262/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove357 v41353/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove392 v40977/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove430 v45159/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove456 v420\
    82/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    483 v45676/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove503 v45121/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove528 v45240/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove549 v45798/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove570 v45874/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove605;v28579/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v31456/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v37304/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove276 v39015/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v33351/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove315 v33615/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove335 v4\
    1217/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve357 v41308/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove392 v40982/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove429 v45143/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove455 v42088/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove482 v45671/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove503 v45118/EN.Certificate.ReplayGluingRows.Block092.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove530 v45210/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove549 v45797/EN.Certificate.ReplayGlui\
    ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove570 v45849/EN.Certificate.Re\
    playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove605;v28580/EN.Certif\
    icate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v31461/E\
    N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 \
    v37305/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move276 v39016/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove294 v33365/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove315 v33632/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove335 v41226/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove357 v41317/EN.Certificate.ReplayGluingRows.Block092.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove392 v40984/EN.Certificate.ReplayGluingRows.Block09\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove430 v45143/EN.Certificate.ReplayGluingRows\
    .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove456 v42077/EN.Certificate.ReplayGl\
    uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove484 v45665/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove504 v45119/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove530 v45219\
    /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove54\
    9 v45788/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove572 v45840/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove606;v32592/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove235 v37068/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove256 v39138/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove277 v40946/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove296 v37237/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove317 v37356/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove336 v41247/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove358 v41338/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove393 v41131/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove433 v419\
    10/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    459 v42129/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove485 v42262/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove506 v41215/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove532 v41935/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove550 v42493/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove573 v42641/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove607;v32616/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v37070/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v39155/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove277 v40947/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 v37238/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove316 v3\
    7377/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve336 v41256/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove358 v41347/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove393 v41129/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove433 v41912/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove459 v42128/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove486 v42264/EN.Certificate.ReplayGluingRows.Block092.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove506 v41213/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove532 v41937/EN.Certificate.ReplayGlui\
    ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove550 v42491/EN.Certificate.Re\
    playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove573 v42643/EN.Certif\
    icate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove607"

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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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

end EN.Certificate.ReplayGluingRows.Block092.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block092.Rows016From000

open EN.Certificate.ReplayGluingRows.Block092
    EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 016 starting at column 000. -/
noncomputable def Row016From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;v01436 v02270;v05041 v05336 v07456 v07546;v01396 v02194;v05058 v05399 v07468 v\
    07558;v01359 v02141;v05010 v05259 v07430 v07520;v05059 v05364 v07461 v07551;v05473 v08330 v063\
    79 v08885;v05461 v08289 v06330 v08787;v05437 v08263 v06295 v08745;v05487 v08323 v06393 v08878;\
    v06349 v08827 v09163 v12118;v06370 v08897 v09150 v12130;v06321 v08792 v09138 v12077;v06244 v08\
    701 v09120 v12053;v06391 v08876 v09175 v12123;v05661 v06631 v08476 v09086;v05640 v06582 v0843\
    6 v09026"

/-- The serialization and relabeling witnesses for row 016 from column 000. -/
noncomputable def Row016From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;v01436/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove0 v02270/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove28;v05041/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove81 v05336/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove116 v07456/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove141 v07546/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove172;v01396/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove0 v02194/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove28;v05058/EN.Certificate\
    .ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove80 v05399/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v07468\
    /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove14\
    0 v07558/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove171;v01359/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove1 v02141/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove29;v05010/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove80 v05259/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove116 v07430/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove141 v07520/EN.Certificate.ReplayGluingRows.Block092.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove172;v05059/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove81 v05364/EN.Certificate.ReplayGluin\
    gRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v07461/EN.Certificate.Rep\
    layGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove143 v07551/EN.Certifi\
    cate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove174;v05473/EN\
    .Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove82 v0\
    8330/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve118 v06379/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove144 v08885/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove175;v05461/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove82 v08289/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove118 v06330/EN.Certificate.ReplayGluingRows.Block092.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0001.maskMove144 v08787/EN.Certificate.ReplayGluingRows.Block092.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove175;v05437/EN.Certificate.ReplayGluingRows.Bl\
    ock092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove82 v08263/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove117 v06295/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove144 v08745/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove175;v05487/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove82 v08\
    323/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
    e117 v06393/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001\
    .maskMove144 v08878/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove175;v06349/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove84 v08827/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove119 v09163/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove146 v12118/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove177;v06370/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v08897/EN.Certificate.ReplayGluingR\
    ows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove119 v09150/EN.Certificate.Repla\
    yGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove145 v12130/EN.Certifica\
    te.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove176;v06321/EN.C\
    ertificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v087\
    92/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    119 v09138/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove145 v12077/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove176;v06244/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove84 v08701/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove119 v09120/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0001.maskMove146 v12053/EN.Certificate.ReplayGluingRows.Block092.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove177;v06391/EN.Certificate.ReplayGluingRows.Bloc\
    k092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v08876/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove119 v09175/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove148 v12123/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove179;v05661/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove85 v0663\
    1/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove1\
    22 v08476/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove150 v09086/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0001.maskMove183;v05640/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove85 v06582/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove122 v08436/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove149 v09026/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove182"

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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
    ";;;;;;;;;;;;;;;;;v16868 v16889 v17066 v17097 v17066 v17097 v17523 v17538 v24642 v24669 v24783 \
    v24838 v24783 v24838 v25327 v25356;v05034 v05329 v07467 v07557;v16870 v16891 v17068 v17099 v17\
    078 v17109 v17525 v17540 v24643 v24670 v24784 v24839 v24796 v24851 v25328 v25357;v05028 v0532\
    2 v07431 v07521;v16863 v16884 v17065 v17096 v17060 v17091 v17519 v17534 v24632 v24659 v24781 v\
    24836 v24762 v24817 v25315 v25344;v16869 v16890 v17067 v17098 v17071 v17102 v17524 v17539 v246\
    38 v24665 v24782 v24837 v24777 v24832 v25323 v25352;v17984 v18103 v18039 v18184 v24640 v24667 \
    v24779 v24834 v18980 v20049 v19460 v20088 v26095 v28165 v26644 v28231;v17982 v18101 v18037 v18\
    182 v24639 v24666 v24778 v24833 v18976 v20052 v19452 v20091 v26084 v28167 v26622 v28233;v1798\
    1 v18100 v18036 v18181 v24631 v24658 v24775 v24830 v18972 v20051 v19447 v20090 v26077 v28166 v\
    26614 v28232;v17983 v18102 v18038 v18183 v24637 v24664 v24776 v24831 v18983 v20048 v19463 v200\
    87 v26099 v28163 v26640 v28229;v21810 v21879 v21939 v22009 v24769 v24824 v25321 v25350 v26101 \
    v28161 v26648 v28227 v30505 v34887 v35154 v35185;v21812 v21881 v21941 v22011 v24794 v24849 v25\
    325 v25354 v26088 v28157 v26634 v28223 v30511 v34898 v35156 v35187;v21809 v21878 v21938 v2200\
    8 v24793 v24848 v25324 v25353 v26082 v28160 v26621 v28226 v30501 v34900 v35158 v35189;v21808 v\
    21877 v21937 v22007 v24761 v24816 v25314 v25343 v26075 v28159 v26613 v28225 v30490 v34881 v351\
    49 v35180;v21811 v21880 v21940 v22010 v24776 v24831 v25322 v25351 v26097 v28156 v26639 v28222 \
    v30517 v34875 v35143 v35174;v18047 v18424 v18490 v18590 v19011 v19499 v20378 v20407 v25663 v25\
    830 v25827 v26492 v26150 v26710 v28947 v28993;v18041 v18422 v18488 v18588 v19007 v19491 v2038\
    1 v20410 v25656 v25813 v25812 v26478 v26139 v26688 v28949 v28995"

/-- Consecutive entries of Row017From000Witnesses, part 0. -/
noncomputable def Row017From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;;;;v16868/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Ma\
    skMo\
    ves.Part0001.maskMove236 v16889/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0002.maskMove257 v17066/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0002.maskMove278 v17097/EN.Certificate.ReplayGluingRows.Block092.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0002.maskMove297 v17066/EN.Certificate.ReplayGluingRows.Block0\
    92.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove319 v17097/EN.Certificate.ReplayGluingRow\
    s.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v17523/EN.Certificate.ReplayG\
    luingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove359 v17538/EN.Certificate\
    .ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove394 v24642/EN.Cer\
    tificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove435 v2466\
    9/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove4\
    62 v24783/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.m\
    askMove487 v24838/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0003.maskMove507 v24783/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0004.maskMove533 v24838/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0004.maskMove552 v25327/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0004.maskMove575 v25356/EN.Certificate.ReplayGluingRows.Block092.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0004.maskMove608;v05034/EN.Certificate.ReplayGluingRows.Bloc\
    k092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove55 v05329/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove73 v07467/EN.Certificate.ReplayG\
    luingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove120 v07557/EN.Certificate\
    .ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove180;v16870/EN.Cer\
    tificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v1689\
    1/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove2\
    57 v17068/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.m\
    askMove278 v17099/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0002.maskMove297 v17078/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0002.maskMove319 v17109/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0002.maskMove337 v17525/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0002.maskMove359 v17540/EN.Certificate.ReplayGluingRows.Block092.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0003.maskMove394 v24643/EN.Certificate.ReplayGluingRows.Bloc\
    k092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove435 v24670/EN.Certificate.ReplayGluingR\
    ows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove462 v24784/EN.Certificate.Repla\
    yGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove487 v24839/EN.Certifica\
    te.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove507 v24796/EN.C\
    ertificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove533 v24\
    851/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMov\
    e552 v25328/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004\
    .maskMove575 v25357/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0004.maskMove608;v05028/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove54 v05322/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove73 v07431/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove121 v07521/EN.Certificate.ReplayGluingRows.Block092.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove181;v16863/EN.Certificate.ReplayGluingRows.Bloc\
    k092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove237 v16884/EN.Certificate.ReplayGluingR\
    ows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove258 v17065/EN.Certificate.Repla\
    yGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 v17096/EN.Certifica\
    te.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove297 v17060/EN.C\
    ertificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove319 v17\
    091/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMov\
    e337 v17519/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002\
    .maskMove361 v17534/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0003.maskMove396 v24632/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0003.maskMove436 v24659/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0003.maskMove463 v24781/EN.Certificate.ReplayGluingRows.Block092.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0003.maskMove487 v24836/EN.Certificate.ReplayGluingRows.Block092.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove507 v24762/EN.Certificate.ReplayGluingRows.Bl\
    ock092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove533 v24817/EN.Certificate.ReplayGluin\
    gRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove552 v25315/EN.Certificate.Rep\
    layGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove577 v25344/EN.Certifi\
    cate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove610;v16869/EN\
    .Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v\
    16890/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskM\
    ove257 v17067/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    02.maskMove278 v17098/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0002.maskMove297 v17071/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0002.maskMove319 v17102/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0002.maskMove337 v17524/EN.Certificate.ReplayGluingRows.Block092.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0002.maskMove360 v17539/EN.Certificate.ReplayGluingRows.Block092\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove395 v24638/EN.Certificate.ReplayGluingRows.\
    Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove436 v24665/EN.Certificate.ReplayGlu\
    ingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove463 v24782/EN.Certificate.R\
    eplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove487 v24837/EN.Certi\
    ficate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove507 v24777/\
    EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove53\
    3 v24832/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove552 v25323/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove578 v25352/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove611;v17984/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove239 v18103/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove259 v18039/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v18184/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove299 v24640/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove322 v24667/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v24779/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove365 v24834/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove400 v189\
    80/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    437 v20049/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove464 v19460/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove488 v20088/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove508 v26095/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove534 v28165/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove553 v26644/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove579 v28231/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove612;v17982/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove239 v18101/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove259 v18037/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v18182/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove299 v2\
    4639/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve322 v24666/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove340 v24778/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove365 v24833/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove400 v18976/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove437 v20052/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove464 v19452/EN.Certificate.ReplayGluingRows.Block092.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove488 v20091/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove508 v26084/EN.Certificate.ReplayGlui\
    ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove534 v28167/EN.Certificate.Re\
    playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove553 v26622/EN.Certif\
    icate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove579 v28233/E\
    N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove612;\
    v17981/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move239 v18100/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove259 v18036/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove280 v18181/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove299 v24631/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove321 v24658/EN.Certificate.ReplayGluingRows.Block092.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove339 v24775/EN.Certificate.ReplayGluingRows.Block09\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove365 v24830/EN.Certificate.ReplayGluingRows\
    .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove400 v18972/EN.Certificate.ReplayGl\
    uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove437 v20051/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove464 v19447/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove488 v20090\
    /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove50\
    8 v26077/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove534 v28166/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove553 v26614/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove579 v28232/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove612;v17983/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove239 v18102/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove259 v18038/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v18183/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove299 v24637/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove322 v24664/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v24776/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove365 v248\
    31/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    400 v18983/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove437 v20048/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove464 v19463/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove488 v20087/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove508 v26099/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove534 v28163/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove553 v26640/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove579 v28229/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove612;v21810/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v21879/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v21939/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove282 v2\
    2009/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve301 v24769/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove324 v24824/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove342 v25321/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove370 v25350/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove405 v26101/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove441 v28161/EN.Certificate.ReplayGluingRows.Block092.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove468 v26648/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove491 v28227/EN.Certificate.ReplayGlui\
    ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove511 v30505/EN.Certificate.Re\
    playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove536 v34887/EN.Certif\
    icate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove555 v35154/E\
    N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove584 \
    v35185/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move617;v21812/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove243 v21881/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove262 v21941/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove282 v22011/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove301 v24794/EN.Certificate.ReplayGluingRows.Block092.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove324 v24849/EN.Certificate.ReplayGluingRows.Block09\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove342 v25325/EN.Certificate.ReplayGluingRows\
    .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove370 v25354/EN.Certificate.ReplayGl\
    uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove405 v26088/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove441 v28157/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove468 v26634\
    /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove49\
    1 v28223/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove511 v30511/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove536 v34898/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove555 v35156/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove584 v35187/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove617"

/-- Consecutive entries of Row017From000Witnesses, part 1. -/
noncomputable def Row017From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v21809/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v21878/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v21938/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove282 v22008/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove301 v24793/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove324 v24848/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove342 v253\
    24/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    370 v25353/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove405 v26082/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove441 v28160/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove468 v26621/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove491 v28226/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove511 v30501/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove536 v34900/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove555 v35158/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove584 v35189/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove617;v21808/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v21877/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v2\
    1937/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve282 v22007/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove301 v24761/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove324 v24816/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove342 v25314/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove371 v25343/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove406 v26075/EN.Certificate.ReplayGluingRows.Block092.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove441 v28159/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove468 v26613/EN.Certificate.ReplayGlui\
    ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove491 v28225/EN.Certificate.Re\
    playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove511 v30490/EN.Certif\
    icate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove536 v34881/E\
    N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove555 \
    v35149/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move585 v35180/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove618;v21811/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove243 v21880/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove262 v21940/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove282 v22010/EN.Certificate.ReplayGluingRows.Block092.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove301 v24776/EN.Certificate.ReplayGluingRows.Block09\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove324 v24831/EN.Certificate.ReplayGluingRows\
    .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove342 v25322/EN.Certificate.ReplayGl\
    uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove370 v25351/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove405 v26097/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove441 v28156\
    /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove46\
    8 v26639/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove491 v28222/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove511 v30517/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove536 v34875/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove555 v35143/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove585 v35174/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove618;v18047/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove247 v18424/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v18490/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove286 v18590/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove305 v19011/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove327 v194\
    99/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    345 v20378/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove380 v20407/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove415 v25663/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove446 v25830/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove473 v25827/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove496 v26492/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove516 v26150/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove542 v26710/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove561 v28947/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove596 v28993/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove629;v18041/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove247 v1\
    8422/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve267 v18488/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove286 v18588/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove305 v19007/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove327 v19491/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove345 v20381/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove380 v20410/EN.Certificate.ReplayGluingRows.Block092.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove415 v25656/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove446 v25813/EN.Certificate.ReplayGlui\
    ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove473 v25812/EN.Certificate.Re\
    playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove496 v26478/EN.Certif\
    icate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove516 v26139/E\
    N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove542 \
    v26688/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move561 v28949/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove596 v28995/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove629"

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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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

end EN.Certificate.ReplayGluingRows.Block092.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block092.Rows016From000

open EN.Certificate.ReplayGluingRows.Block092
    EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 018 starting at column 000. -/
noncomputable def Row018From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;v01378 v02159;v05047 v05392 v07473 v07563;v01317 v02078;v05004 v05252 v0743\
    6 v07526;v05053 v05357 v07467 v07557;v05456 v08294 v06316 v08801;v05451 v08277 v06302 v08766;v\
    05423 v08242 v06267 v08724;v05462 v08287 v06323 v08794;v06307 v08771 v09137 v12076;v06314 v087\
    99 v09132 v12082;v06300 v08764 v09127 v12065;v06223 v08673 v09101 v12033;v06328 v08785 v09137 \
    v12076;v05626 v06568 v08435 v09025;v05619 v06554 v08422 v09006"

/-- The serialization and relabeling witnesses for row 018 from column 000. -/
noncomputable def Row018From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;v01378/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove0 v02159/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove28;v05047/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0000.maskMove80 v05392/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v07473/EN.Certificate.ReplayGluingRows.Block092.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove141 v07563/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove172;v01317/EN.Certificate.ReplayGlui\
    ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove1 v02078/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove29;v05004/EN.Certifica\
    te.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove80 v05252/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v074\
    36/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    141 v07526/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove172;v05053/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove80 v05357/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove116 v07467/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0001.maskMove143 v07557/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0001.maskMove174;v05456/EN.Certificate.ReplayGluingRows.Block092.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove82 v08294/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove117 v06316/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove144 v08801/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove175;v05451/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove82 v08277/EN.Cer\
    tificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove117 v0630\
    2/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove1\
    44 v08766/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove175;v05423/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove82 v08242/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove117 v06267/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove144 v08724/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove175;v05462/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove83 v08287/EN.Certificate.ReplayGluingRows.Block0\
    92.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove117 v06323/EN.Certificate.ReplayGluingRow\
    s.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove144 v08794/EN.Certificate.ReplayG\
    luingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove175;v06307/EN.Certificate\
    .ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v08771/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove119 v09137\
    /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove14\
    6 v12076/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove177;v06314/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove84 v08799/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove119 v09132/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove146 v12082/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove177;v06300/EN.Certificate.ReplayGluingRows.Block092.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v08764/EN.Certificate.ReplayGluingRows.Block09\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove119 v09127/EN.Certificate.ReplayGluingRows\
    .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove146 v12065/EN.Certificate.ReplayGl\
    uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove177;v06223/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v08673/EN.Certi\
    ficate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove119 v09101/\
    EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove14\
    6 v12033/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove177;v06328/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove84 v08785/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove119 v09137/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove148 v12076/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove179;v05626/EN.Certificate.ReplayGluingRows.Block092.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove85 v06568/EN.Certificate.ReplayGluingRows.Block09\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove122 v08435/EN.Certificate.ReplayGluingRows\
    .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove150 v09025/EN.Certificate.ReplayGl\
    uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove183;v05619/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove85 v06554/EN.Certi\
    ficate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove122 v08422/\
    EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove15\
    0 v09006/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove183"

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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
    ";;;;;;;;;;;;;;;;;;;v16874 v16895 v17079 v17110 v17079 v17110 v17526 v17541 v24645 v24672 \
      v24798 v24853 v24798 v24853 v25330 v25359;v05022 v05378 v07437 v07527;v16865 v16886 v170\
      75 v17106 v17061 v17092 v17520 v17535 v24633 v24660 v24789 v24844 v24763 v24818 v25316 v\
      25345;v16873 v16894 v17078 v17109 v17072 v17103 v17525 v17540 v24639 v24666 v24793 v2484\
      8 v24778 v24833 v25324 v25353;v17987 v18115 v18051 v18196 v24646 v24673 v24799 v24854 v1\
      8974 v20060 v19450 v20099 v26080 v28182 v26620 v28248;v17985 v18113 v18049 v18194 v2464\
      5 v24672 v24798 v24853 v18973 v20063 v19448 v20102 v26078 v28187 v26616 v28253;v17980 v1\
      8110 v18046 v18191 v24633 v24660 v24789 v24844 v18969 v20062 v19443 v20101 v26071 v2818\
      5 v26608 v28251;v17988 v18114 v18050 v18195 v24639 v24666 v24793 v24848 v18975 v20056 v1\
      9451 v20095 v26081 v28173 v26619 v28239;v21815 v21894 v21952 v22022 v24771 v24826 v2532\
      4 v25353 v26083 v28188 v26623 v28254 v30499 v34891 v35158 v35189;v21816 v21896 v21953 v2\
      2023 v24799 v24854 v25331 v25360 v26079 v28178 v26618 v28244 v30500 v34903 v35161 v35192\
      \x3bv21813 v21893 v21951 v22021 v24798 v24853 v25330 v25359 v26078 v28187 v26616 v28253 \
      v30498 v34904 v35162 v35193;v21807 v21889 v21948 v22018 v24763 v24818 v25316 v25345 v260\
      71 v28185 v26608 v28251 v30487 v34883 v35151 v35182;v21817 v21895 v21952 v22022 v24778 v\
      24833 v25324 v25353 v26081 v28173 v26619 v28239 v30502 v34877 v35145 v35176;v18043 v1842\
      7 v18508 v18608 v19005 v19489 v20381 v20410 v25658 v25815 v25816 v26480 v26135 v26686 v2\
      8949 v28995;v18040 v18425 v18506 v18606 v19004 v19487 v20384 v20413 v25655 v25810 v2581\
      0 v26476 v26133 v26682 v28954 v29000"

/-- Consecutive entries of Row019From000Witnesses, part 0. -/
noncomputable def Row019From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;v16874/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.\
    Mask\
    Moves.Part0001.maskMove236 v16895/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0002.maskMove257 v17079/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0002.maskMove278 v17110/EN.Certificate.ReplayGluingRows.Block092.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0002.maskMove297 v17079/EN.Certificate.ReplayGluingRows.Bloc\
    k092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove319 v17110/EN.Certificate.ReplayGluingR\
    ows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v17526/EN.Certificate.Repla\
    yGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove359 v17541/EN.Certifica\
    te.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove394 v24645/EN.C\
    ertificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove435 v24\
    672/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMov\
    e462 v24798/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003\
    .maskMove487 v24853/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0003.maskMove507 v24798/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0004.maskMove533 v24853/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0004.maskMove552 v25330/EN.Certificate.ReplayGluingRows.Block092.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0004.maskMove575 v25359/EN.Certificate.ReplayGluingRows.Block092.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove608;v05022/EN.Certificate.ReplayGluingRows.Bl\
    ock092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove54 v05378/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove73 v07437/EN.Certificate.Repla\
    yGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove121 v07527/EN.Certifica\
    te.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove181;v16865/EN.C\
    ertificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove237 v16\
    886/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMov\
    e258 v17075/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002\
    .maskMove278 v17106/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0002.maskMove297 v17061/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0002.maskMove319 v17092/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0002.maskMove337 v17520/EN.Certificate.ReplayGluingRows.Block092.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0002.maskMove361 v17535/EN.Certificate.ReplayGluingRows.Block092.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove396 v24633/EN.Certificate.ReplayGluingRows.Bl\
    ock092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove436 v24660/EN.Certificate.ReplayGluin\
    gRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove463 v24789/EN.Certificate.Rep\
    layGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove487 v24844/EN.Certifi\
    cate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove507 v24763/EN\
    .Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove533 v\
    24818/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskM\
    ove552 v25316/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    04.maskMove577 v25345/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0004.maskMove610;v16873/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0001.maskMove237 v16894/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0002.maskMove258 v17078/EN.Certificate.ReplayGluingRows.Block092.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0002.maskMove279 v17109/EN.Certificate.ReplayGluingRows.Block092\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove298 v17072/EN.Certificate.ReplayGluingRows.\
    Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove319 v17103/EN.Certificate.ReplayGlu\
    ingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v17525/EN.Certificate.R\
    eplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove363 v17540/EN.Certi\
    ficate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove398 v24639/\
    EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove43\
    6 v24666/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove463 v24793/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove487 v24848/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove507 v24778/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove533 v24833/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove552 v25324/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove578 v25353/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove611;v17987/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove238 v18115/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove259 v18051/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v18196/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove299 v246\
    46/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    322 v24673/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove340 v24799/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove365 v24854/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove400 v18974/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove437 v20060/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove464 v19450/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove488 v20099/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove508 v26080/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove534 v28182/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove553 v26620/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove579 v28248/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove612;v1\
    7985/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve238 v18113/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove259 v18049/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove280 v18194/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove299 v24645/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove322 v24672/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v24798/EN.Certificate.ReplayGluingRows.Block092.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove365 v24853/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove400 v18973/EN.Certificate.ReplayGlui\
    ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove437 v20063/EN.Certificate.Re\
    playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove464 v19448/EN.Certif\
    icate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove488 v20102/E\
    N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove508 \
    v26078/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move534 v28187/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove553 v26616/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove579 v28253/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove612;v17980/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove238 v18110/EN.Certificate.ReplayGluingRows.Block092.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove259 v18046/EN.Certificate.ReplayGluingRows.Block09\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v18191/EN.Certificate.ReplayGluingRows\
    .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove299 v24633/EN.Certificate.ReplayGl\
    uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove321 v24660/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove339 v24789/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove365 v24844\
    /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove40\
    0 v18969/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove437 v20062/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove464 v19443/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove488 v20101/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove508 v26071/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove534 v28185/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove553 v26608/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove579 v28251/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove612;v17988/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove238 v18114/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove259 v18050/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v181\
    95/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    299 v24639/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove321 v24666/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove339 v24793/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove365 v24848/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove400 v18975/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove437 v20056/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove464 v19451/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove488 v20095/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove508 v26081/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove534 v28173/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove553 v26619/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove579 v2\
    8239/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve612;v21815/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove242 v21894/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove262 v21952/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove282 v22022/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove301 v24771/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove324 v24826/EN.Certificate.ReplayGluingRows.Block092.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove342 v25324/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove371 v25353/EN.Certificate.ReplayGlui\
    ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove406 v26083/EN.Certificate.Re\
    playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove441 v28188/EN.Certif\
    icate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove468 v26623/E\
    N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove491 \
    v28254/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move511 v30499/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove536 v34891/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove555 v35158/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove585 v35189/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove618;v21816/EN.Certificate.ReplayGluingRows.Block092.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v21896/EN.Certificate.ReplayGluingRows.Block09\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v21953/EN.Certificate.ReplayGluingRows\
    .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove282 v22023/EN.Certificate.ReplayGl\
    uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove301 v24799/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove324 v24854/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove342 v25331\
    /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove37\
    0 v25360/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove405 v26079/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove441 v28178/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove468 v26618/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove491 v28244/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove511 v30500/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove536 v34903/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove555 v35161/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove584 v35192/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove617;v21813/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v21893/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v219\
    51/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    282 v22021/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove301 v24798/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove324 v24853/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove342 v25330/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove370 v25359/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove405 v26078/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove441 v28187/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove468 v26616/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove491 v28253/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove511 v30498/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove536 v34904/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove555 v3\
    5162/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve584 v35193/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove617"

/-- Consecutive entries of Row019From000Witnesses, part 1. -/
noncomputable def Row019From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v21807/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove242 v21889/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove262 v21948/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove282 v22018/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove301 v24763/EN.Certificate.ReplayGluingRows.Block092.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove324 v24818/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove342 v25316/EN.Certificate.ReplayGlui\
    ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove371 v25345/EN.Certificate.Re\
    playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove406 v26071/EN.Certif\
    icate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove441 v28185/E\
    N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove468 \
    v26608/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move491 v28251/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove511 v30487/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove536 v34883/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove555 v35151/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove585 v35182/EN.Certificate.ReplayGluingRows.Block092.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove618;v21817/EN.Certificate.ReplayGluingRows.Block09\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v21895/EN.Certificate.ReplayGluingRows\
    .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v21952/EN.Certificate.ReplayGl\
    uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove283 v22022/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove302 v24778/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove324 v24833\
    /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove34\
    2 v25324/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove373 v25353/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove408 v26081/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove441 v28173/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove468 v26619/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove491 v28239/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove511 v30502/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove536 v34877/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove555 v35145/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove585 v35176/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove618;v18043/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove247 v184\
    27/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    266 v18508/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove286 v18608/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove305 v19005/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove327 v19489/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove345 v20381/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove381 v20410/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove416 v25658/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove447 v25815/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove473 v25816/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove496 v26480/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove517 v26135/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove542 v2\
    6686/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve561 v28949/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove597 v28995/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove630;v18040/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove247 v18425/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove266 v18506/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove286 v18606/EN.Certificate.ReplayGluingRows.Block092.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove305 v19004/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove327 v19487/EN.Certificate.ReplayGlui\
    ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove345 v20384/EN.Certificate.Re\
    playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove380 v20413/EN.Certif\
    icate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove415 v25655/E\
    N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove447 \
    v25810/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move473 v25810/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove496 v26476/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove517 v26133/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove542 v26682/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove561 v28954/EN.Certificate.ReplayGluingRows.Block092.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove596 v29000/EN.Certificate.ReplayGluingRows.Block09\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove629"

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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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

end EN.Certificate.ReplayGluingRows.Block092.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block092.Rows016From000

open EN.Certificate.ReplayGluingRows.Block092
    EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 020 starting at column 000. -/
noncomputable def Row020From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;v01299 v02059;v04997 v05245 v07424 v07514;v05033 v05350 v07431 v07521;v054\
    31 v08272 v06239 v08710;v05424 v08244 v06225 v08675;v05418 v08237 v06218 v08668;v05438 v08265 \
    v06246 v08703;v06272 v08729 v09121 v12054;v06279 v08757 v09108 v12060;v06265 v08722 v09102 v12\
    034;v06216 v08666 v09096 v12028;v06293 v08743 v09121 v12054;v05563 v06491 v08390 v08968;v0555\
    6 v06477 v08362 v08933"

/-- The serialization and relabeling witnesses for row 020 from column 000. -/
noncomputable def Row020From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;v01299/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b\
      7.MaskMoves.Part0000.maskMove0 v02059/EN.Certificate.ReplayGluingRows.Block092.SharedRow\
      sb657caa4c1b7.MaskMoves.Part0000.maskMove28;v04997/EN.Certificate.ReplayGluingRows.Block\
      092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove80 v05245/EN.Certificate.ReplayGlu\
      ingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v07424/EN.Certifi\
      cate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove141 v07\
      514/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
      askMove172;v05033/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMo\
      ves.Part0000.maskMove80 v05350/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0000.maskMove116 v07431/EN.Certificate.ReplayGluingRows.Block092.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove142 v07521/EN.Certificate.ReplayGluingRo\
      ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove173;v05431/EN.Certificate.\
      ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove83 v08272/EN\
      .Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
      e118 v06239/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Pa\
      rt0001.maskMove144 v08710/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b\
      7.MaskMoves.Part0001.maskMove175;v05424/EN.Certificate.ReplayGluingRows.Block092.SharedR\
      owsb657caa4c1b7.MaskMoves.Part0000.maskMove83 v08244/EN.Certificate.ReplayGluingRows.Blo\
      ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove118 v06225/EN.Certificate.Replay\
      GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove144 v08675/EN.Cert\
      ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove175;\
      v05418/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      0.maskMove82 v08237/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mask\
      Moves.Part0000.maskMove117 v06218/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb65\
      7caa4c1b7.MaskMoves.Part0001.maskMove144 v08668/EN.Certificate.ReplayGluingRows.Block092\
      .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove175;v05438/EN.Certificate.ReplayGluin\
      gRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove83 v08265/EN.Certificat\
      e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove118 v06246\
      /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
      Move144 v08703/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0001.maskMove175;v06272/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0000.maskMove84 v08729/EN.Certificate.ReplayGluingRows.Block092.Share\
      dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove119 v09121/EN.Certificate.ReplayGluingRows.\
      Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove145 v12054/EN.Certificate.Rep\
      layGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove176;v06279/EN.C\
      ertificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove8\
      4 v08757/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      000.maskMove119 v09108/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
      askMoves.Part0001.maskMove145 v12060/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
      b657caa4c1b7.MaskMoves.Part0001.maskMove176;v06265/EN.Certificate.ReplayGluingRows.Block\
      092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v08722/EN.Certificate.ReplayGlu\
      ingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove119 v09102/EN.Certifi\
      cate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove145 v12\
      034/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
      askMove176;v06216/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMo\
      ves.Part0000.maskMove84 v08666/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0000.maskMove119 v09096/EN.Certificate.ReplayGluingRows.Block092.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove146 v12028/EN.Certificate.ReplayGluingRo\
      ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove177;v06293/EN.Certificate.\
      ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v08743/EN\
      .Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
      e119 v09121/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Pa\
      rt0001.maskMove147 v12054/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b\
      7.MaskMoves.Part0001.maskMove178;v05563/EN.Certificate.ReplayGluingRows.Block092.SharedR\
      owsb657caa4c1b7.MaskMoves.Part0000.maskMove85 v06491/EN.Certificate.ReplayGluingRows.Blo\
      ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove122 v08390/EN.Certificate.Replay\
      GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove149 v08968/EN.Cert\
      ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove182;\
      v05556/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      0.maskMove85 v06477/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mask\
      Moves.Part0000.maskMove122 v08362/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb65\
      7caa4c1b7.MaskMoves.Part0001.maskMove149 v08933/EN.Certificate.ReplayGluingRows.Block092\
      .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove182"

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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
    ";;;;;;;;;;;;;;;;;;;;;v16862 v16883 v17059 v17090 v17059 v17090 v17518 v17533 v24630 v24657 v24\
    760 v24815 v24760 v24815 v25313 v25342;v16864 v16885 v17060 v17091 v17070 v17101 v17519 v1753\
    4 v24631 v24658 v24761 v24816 v24775 v24830 v25314 v25343;v17978 v18090 v18026 v18163 v24634 v\
    24661 v24764 v24819 v18965 v20037 v19439 v20076 v26065 v28141 v26603 v28207;v17977 v18088 v180\
    24 v18161 v24633 v24660 v24763 v24818 v18964 v20039 v19437 v20078 v26063 v28143 v26599 v28209;\
    v17976 v18087 v18023 v18160 v24630 v24657 v24760 v24815 v18963 v20038 v19436 v20077 v26062 v28\
    142 v26598 v28208;v17978 v18089 v18025 v18162 v24631 v24658 v24761 v24816 v18966 v20036 v1944\
    0 v20075 v26066 v28139 v26602 v28205;v21804 v21864 v21932 v21995 v24768 v24823 v25314 v25343 v\
    26068 v28144 v26606 v28210 v30494 v34886 v35149 v35180;v21805 v21866 v21933 v21996 v24790 v248\
    45 v25317 v25346 v26064 v28140 v26601 v28206 v30495 v34894 v35150 v35181;v21803 v21863 v21931 \
    v21994 v24789 v24844 v25316 v25345 v26063 v28143 v26599 v28209 v30493 v34895 v35151 v35182;v21\
    802 v21862 v21930 v21993 v24760 v24815 v25313 v25342 v26062 v28142 v26598 v28208 v30486 v3488\
    0 v35148 v35179;v21805 v21865 v21932 v21995 v24775 v24830 v25314 v25343 v26066 v28139 v26602 v\
    28205 v30497 v34874 v35142 v35173;v18025 v18410 v18475 v18566 v18996 v19478 v20367 v20396 v256\
    46 v25791 v25792 v26465 v26120 v26669 v28926 v28972;v18022 v18409 v18473 v18564 v18995 v19476 \
    v20369 v20398 v25643 v25786 v25786 v26461 v26118 v26665 v28928 v28974"

/-- Consecutive entries of Row021From000Witnesses, part 0. -/
noncomputable def Row021From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;v16862/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b\
    7.Ma\
    skMoves.Part0001.maskMove236 v16883/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0002.maskMove257 v17059/EN.Certificate.ReplayGluingRows.Block092.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0002.maskMove278 v17090/EN.Certificate.ReplayGluingRows.Block092.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove297 v17059/EN.Certificate.ReplayGluingRows.Bl\
    ock092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove319 v17090/EN.Certificate.ReplayGluin\
    gRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v17518/EN.Certificate.Rep\
    layGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove359 v17533/EN.Certifi\
    cate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove394 v24630/EN\
    .Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove435 v\
    24657/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskM\
    ove462 v24760/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    03.maskMove487 v24815/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0003.maskMove507 v24760/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0004.maskMove533 v24815/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0004.maskMove552 v25313/EN.Certificate.ReplayGluingRows.Block092.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0004.maskMove575 v25342/EN.Certificate.ReplayGluingRows.Block092\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove608;v16864/EN.Certificate.ReplayGluingRows.\
    Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v16885/EN.Certificate.ReplayGlu\
    ingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove257 v17060/EN.Certificate.R\
    eplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove279 v17091/EN.Certi\
    ficate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove298 v17070/\
    EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove31\
    9 v17101/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove337 v17519/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove362 v17534/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove397 v24631/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove435 v24658/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove462 v24761/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove487 v24816/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove507 v24775/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove533 v24830/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove552 v25314/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove576 v25343/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove609;v179\
    78/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    238 v18090/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove259 v18026/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove280 v18163/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove299 v24634/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove322 v24661/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove340 v24764/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove365 v24819/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove400 v18965/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove437 v20037/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove464 v19439/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove488 v20076/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove508 v2\
    6065/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve534 v28141/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove553 v26603/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove579 v28207/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove612;v17977/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove238 v18088/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove259 v18024/EN.Certificate.ReplayGluingRows.Block092.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v18161/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove299 v24633/EN.Certificate.ReplayGlui\
    ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove322 v24660/EN.Certificate.Re\
    playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v24763/EN.Certif\
    icate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove365 v24818/E\
    N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove400 \
    v18964/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move437 v20039/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove464 v19437/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove488 v20078/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove508 v26063/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove534 v28143/EN.Certificate.ReplayGluingRows.Block092.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove553 v26599/EN.Certificate.ReplayGluingRows.Block09\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove579 v28209/EN.Certificate.ReplayGluingRows\
    .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove612;v17976/EN.Certificate.ReplayGl\
    uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove238 v18087/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove259 v18023/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v18160\
    /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove29\
    9 v24630/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove322 v24657/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove340 v24760/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove365 v24815/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove400 v18963/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove437 v20038/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove464 v19436/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove488 v20077/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove508 v26062/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove534 v28142/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove553 v26598/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove579 v282\
    08/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    612;v17978/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove239 v18089/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove259 v18025/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove280 v18162/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove299 v24631/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove322 v24658/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v24761/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove365 v24816/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove400 v18966/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove437 v20036/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove464 v19440/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove488 v2\
    0075/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve508 v26066/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove534 v28139/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove553 v26602/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove579 v28205/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove612;v21804/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v21864/EN.Certificate.ReplayGluingRows.Block092.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v21932/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove282 v21995/EN.Certificate.ReplayGlui\
    ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove301 v24768/EN.Certificate.Re\
    playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove324 v24823/EN.Certif\
    icate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove342 v25314/E\
    N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove370 \
    v25343/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move405 v26068/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove441 v28144/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove468 v26606/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove491 v28210/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove511 v30494/EN.Certificate.ReplayGluingRows.Block092.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove536 v34886/EN.Certificate.ReplayGluingRows.Block09\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove555 v35149/EN.Certificate.ReplayGluingRows\
    .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove584 v35180/EN.Certificate.ReplayGl\
    uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove617;v21805/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v21866/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v21933\
    /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove28\
    2 v21996/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove301 v24790/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove324 v24845/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove342 v25317/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove370 v25346/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove405 v26064/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove441 v28140/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove468 v26601/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove491 v28206/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove511 v30495/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove536 v34894/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove555 v351\
    50/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    584 v35181/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove617;v21803/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove242 v21863/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove262 v21931/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove282 v21994/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove301 v24789/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove324 v24844/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove342 v25316/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove370 v25345/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove405 v26063/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove441 v28143/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove468 v2\
    6599/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve491 v28209/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove511 v30493/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove536 v34895/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove555 v35151/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove584 v35182/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove617;v21802/EN.Certificate.ReplayGluingRows.Block092.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v21862/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v21930/EN.Certificate.ReplayGlui\
    ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove282 v21993/EN.Certificate.Re\
    playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove301 v24760/EN.Certif\
    icate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove324 v24815/E\
    N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove342 \
    v25313/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move370 v25342/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove405 v26062/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove441 v28142/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove468 v26598/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove491 v28208/EN.Certificate.ReplayGluingRows.Block092.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove511 v30486/EN.Certificate.ReplayGluingRows.Block09\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove536 v34880/EN.Certificate.ReplayGluingRows\
    .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove555 v35148/EN.Certificate.ReplayGl\
    uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove584 v35179/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove617"

/-- Consecutive entries of Row021From000Witnesses, part 1. -/
noncomputable def Row021From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v21805/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v21865\
    /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove26\
    2 v21932/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove283 v21995/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove302 v24775/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove324 v24830/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove342 v25314/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove372 v25343/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove407 v26066/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove441 v28139/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove468 v26602/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove491 v28205/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove511 v30497/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove536 v348\
    74/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    555 v35142/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove585 v35173/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove618;v18025/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove247 v18410/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove266 v18475/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove286 v18566/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove305 v18996/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove327 v19478/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove345 v20367/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove380 v20396/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove415 v25646/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove447 v2\
    5791/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve473 v25792/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove496 v26465/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove517 v26120/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove542 v26669/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove561 v28926/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove596 v28972/EN.Certificate.ReplayGluingRows.Block092.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove629;v18022/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove247 v18409/EN.Certificate.ReplayGlui\
    ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove266 v18473/EN.Certificate.Re\
    playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove286 v18564/EN.Certif\
    icate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove305 v18995/E\
    N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove327 \
    v19476/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move345 v20369/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove380 v20398/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove415 v25643/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove447 v25786/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove473 v25786/EN.Certificate.ReplayGluingRows.Block092.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove496 v26461/EN.Certificate.ReplayGluingRows.Block09\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove517 v26118/EN.Certificate.ReplayGluingRows\
    .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove542 v26665/EN.Certificate.ReplayGl\
    uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove561 v28928/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove596 v28974/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove629"

/-- The serialization and relabeling witnesses for row 021 from column 000. -/
noncomputable def Row021From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  Row021From000WitnessesChunk0 ++ Row021From000WitnessesChunk1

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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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

end EN.Certificate.ReplayGluingRows.Block092.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block092.Rows016From000

open EN.Certificate.ReplayGluingRows.Block092
    EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 022 starting at column 000. -/
noncomputable def Row022From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;v16872 v16893 v17071 v17102 v17071 v17102 v17524 v17539 v24637 v24664 v2\
    4776 v24831 v24776 v24831 v25322 v25351;v17988 v18108 v18044 v18189 v24644 v24671 v24785 v2484\
    0 v18981 v20050 v19461 v20089 v26093 v28158 v26643 v28224;v17986 v18106 v18042 v18187 v24643 v\
    24670 v24784 v24839 v18976 v20052 v19452 v20091 v26082 v28160 v26621 v28226;v17982 v18105 v180\
    41 v18186 v24632 v24659 v24781 v24836 v18972 v20051 v19447 v20090 v26075 v28159 v26613 v28225;\
    v17987 v18107 v18043 v18188 v24638 v24665 v24782 v24837 v18983 v20048 v19463 v20087 v26097 v28\
    156 v26639 v28222;v21815 v21885 v21945 v22015 v24770 v24825 v25323 v25352 v26104 v28168 v2665\
    0 v28234 v30508 v34888 v35155 v35186;v21817 v21887 v21946 v22016 v24797 v24852 v25329 v25358 v\
    26090 v28164 v26635 v28230 v30513 v34899 v35157 v35188;v21814 v21884 v21944 v22014 v24796 v248\
    51 v25328 v25357 v26084 v28167 v26622 v28233 v30501 v34900 v35158 v35189;v21809 v21883 v21943 \
    v22013 v24762 v24817 v25315 v25344 v26077 v28166 v26614 v28232 v30490 v34881 v35149 v35180;v21\
    816 v21886 v21945 v22015 v24777 v24832 v25323 v25352 v26099 v28163 v26640 v28229 v30517 v3487\
    5 v35143 v35174;v18050 v18428 v18496 v18596 v19012 v19500 v20379 v20408 v25662 v25826 v25831 v\
    26491 v26148 v26709 v28942 v28988;v18042 v18426 v18494 v18594 v19007 v19491 v20381 v20410 v256\
    56 v25812 v25813 v26478 v26137 v26687 v28944 v28990"

/-- Consecutive entries of Row022From000Witnesses, part 0. -/
noncomputable def Row022From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;v16872/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.M\
    askMoves.Part0001.maskMove236 v16893/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove257 v17071/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove279 v17102/EN.Certificate.ReplayGluingRows.Block092.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove298 v17071/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove320 v17102/EN.Certificate.ReplayGlui\
    ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove338 v17524/EN.Certificate.Re\
    playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove364 v17539/EN.Certif\
    icate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove399 v24637/E\
    N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove435 \
    v24664/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move462 v24776/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove487 v24831/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove507 v24776/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove533 v24831/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove552 v25322/EN.Certificate.ReplayGluingRows.Block092.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove575 v25351/EN.Certificate.ReplayGluingRows.Block09\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove608;v17988/EN.Certificate.ReplayGluingRows\
    .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove239 v18108/EN.Certificate.ReplayGl\
    uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove259 v18044/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v18189/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove299 v24644\
    /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove32\
    2 v24671/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove340 v24785/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove365 v24840/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove400 v18981/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove437 v20050/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove465 v19461/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove488 v20089/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove509 v26093/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove534 v28158/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove553 v26643/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove579 v28224/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove612;v179\
    86/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    239 v18106/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove259 v18042/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove280 v18187/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove299 v24643/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove322 v24670/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove340 v24784/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove365 v24839/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove400 v18976/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove438 v20052/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove465 v19452/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove489 v20091/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove509 v2\
    6082/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve534 v28160/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove553 v26621/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove579 v28226/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove612;v17982/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove238 v18105/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove259 v18041/EN.Certificate.ReplayGluingRows.Block092.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v18186/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove299 v24632/EN.Certificate.ReplayGlui\
    ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove321 v24659/EN.Certificate.Re\
    playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove339 v24781/EN.Certif\
    icate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove365 v24836/E\
    N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove400 \
    v18972/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move438 v20051/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove465 v19447/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove489 v20090/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove509 v26075/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove534 v28159/EN.Certificate.ReplayGluingRows.Block092.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove553 v26613/EN.Certificate.ReplayGluingRows.Block09\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove579 v28225/EN.Certificate.ReplayGluingRows\
    .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove612;v17987/EN.Certificate.ReplayGl\
    uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove239 v18107/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove259 v18043/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v18188\
    /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove29\
    9 v24638/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove321 v24665/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove339 v24782/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove365 v24837/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove400 v18983/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove438 v20048/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove465 v19463/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove489 v20087/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove509 v26097/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove534 v28156/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove553 v26639/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove579 v282\
    22/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    612;v21815/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove243 v21885/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove262 v21945/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove282 v22015/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove301 v24770/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove324 v24825/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove342 v25323/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove371 v25352/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove406 v26104/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove441 v28168/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove468 v26650/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove491 v2\
    8234/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve511 v30508/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove536 v34888/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove555 v35155/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove586 v35186/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove619;v21817/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v21887/EN.Certificate.ReplayGluingRows.Block092.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v21946/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove282 v22016/EN.Certificate.ReplayGlui\
    ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove301 v24797/EN.Certificate.Re\
    playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove324 v24852/EN.Certif\
    icate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove342 v25329/E\
    N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove370 \
    v25358/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move405 v26090/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove441 v28164/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove468 v26635/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove491 v28230/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove511 v30513/EN.Certificate.ReplayGluingRows.Block092.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove536 v34899/EN.Certificate.ReplayGluingRows.Block09\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove556 v35157/EN.Certificate.ReplayGluingRows\
    .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove586 v35188/EN.Certificate.ReplayGl\
    uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove619;v21814/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v21884/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v21944\
    /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove28\
    2 v22014/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove301 v24796/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove324 v24851/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove342 v25328/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove370 v25357/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove405 v26084/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove441 v28167/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove468 v26622/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove491 v28233/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove511 v30501/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove537 v34900/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove556 v351\
    58/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    586 v35189/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove619;v21809/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove242 v21883/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove262 v21943/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove282 v22013/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove301 v24762/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove324 v24817/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove342 v25315/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove371 v25344/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove406 v26077/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove441 v28166/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove468 v2\
    6614/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve491 v28232/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove511 v30490/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove537 v34881/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove556 v35149/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove587 v35180/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove620;v21816/EN.Certificate.ReplayGluingRows.Block092.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v21886/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v21945/EN.Certificate.ReplayGlui\
    ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove283 v22015/EN.Certificate.Re\
    playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove302 v24777/EN.Certif\
    icate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove324 v24832/E\
    N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove342 \
    v25323/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move373 v25352/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove408 v26099/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove441 v28163/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove468 v26640/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove491 v28229/EN.Certificate.ReplayGluingRows.Block092.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove511 v30517/EN.Certificate.ReplayGluingRows.Block09\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove537 v34875/EN.Certificate.ReplayGluingRows\
    .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove556 v35143/EN.Certificate.ReplayGl\
    uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove587 v35174/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove620"

/-- Consecutive entries of Row022From000Witnesses, part 1. -/
noncomputable def Row022From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v18050/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove247 v18428\
    /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove26\
    7 v18496/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove286 v18596/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove305 v19012/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove327 v19500/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove345 v20379/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove382 v20408/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove417 v25662/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove447 v25826/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove473 v25831/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove496 v26491/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove517 v26148/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove542 v267\
    09/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    561 v28942/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove596 v28988/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove629;v18042/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove247 v18426/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove267 v18494/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove286 v18594/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove305 v19007/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove328 v19491/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove346 v20381/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v20410/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove417 v25656/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove447 v2\
    5812/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve473 v25813/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove496 v26478/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove517 v26137/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove542 v26687/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove561 v28944/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove596 v28990/EN.Certificate.ReplayGluingRows.Block092.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove629"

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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
    ";;;;;;;;;;;;;;;;;;;;;;;v18212 v25633 v19046 v26023 v19046 v26023 v20822 v30321 v18629 v25\
      862 v19543 v26765 v19543 v26765 v20952 v30773;v18208 v25629 v19037 v26005 v19034 v26003 \
      v20814 v30311 v18622 v25850 v19528 v26743 v19525 v26741 v20941 v30759;v18203 v25623 v190\
      31 v25998 v19021 v25988 v20811 v30307 v18616 v25843 v19521 v26735 v19510 v26724 v20937 v\
      30754;v18213 v25635 v19049 v26025 v19045 v26014 v20820 v30318 v18630 v25859 v19546 v2676\
      1 v19542 v26764 v20950 v30770;v22168 v25763 v26092 v28171 v22741 v26573 v30514 v34876 v2\
      2907 v30441 v27011 v36815 v23270 v30924 v31012 v37914;v22169 v25769 v26086 v28176 v2274\
      3 v26592 v30512 v34902 v22906 v30452 v27002 v36809 v23272 v30935 v31010 v37923;v22161 v2\
      5757 v26080 v28182 v22728 v26566 v30500 v34903 v22899 v30435 v26996 v36795 v23258 v3091\
      2 v30993 v37896;v22148 v25742 v26073 v28181 v22713 v26549 v30489 v34882 v22888 v30422 v2\
      6990 v36789 v23245 v30897 v30980 v37881;v22170 v25771 v26094 v28183 v22742 v26588 v3050\
      7 v34890 v22908 v30442 v27007 v36803 v23271 v30925 v31005 v37905;v18244 v19091 v25693 v2\
      6056 v18670 v19598 v25912 v26831 v19136 v20852 v26205 v30357 v19653 v20990 v26897 v30818\
      \x3bv18240 v19082 v25685 v26047 v18661 v19583 v25897 v26809 v19124 v20843 v26190 v30346 \
      v19635 v20976 v26873 v30801"

/-- The serialization and relabeling witnesses for row 023 from column 000. -/
noncomputable def Row023From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;v18212/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0001.maskMove241 v25633/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0002.maskMove260 v19046/EN.Certificate.ReplayGluingRows.Block092.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v26023/EN.Certificate.ReplayGluingRows.Block092\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove300 v19046/EN.Certificate.ReplayGluingRows.\
    Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove323 v26023/EN.Certificate.ReplayGlu\
    ingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove341 v20822/EN.Certificate.R\
    eplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove366 v30321/EN.Certi\
    ficate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove401 v18629/\
    EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove44\
    0 v25862/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove467 v19543/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove490 v26765/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove510 v19543/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove535 v26765/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove554 v20952/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove580 v30773/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove613;v18208/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v25629/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove261 v19037/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v26005/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove300 v190\
    34/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    323 v26003/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove341 v20814/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove366 v30311/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove401 v18622/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove440 v25850/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove467 v19528/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove490 v26743/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove510 v19525/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove535 v26741/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove554 v20941/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove580 v30759/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove613;v1\
    8203/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve241 v25623/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove261 v19031/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove281 v25998/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove300 v19021/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove323 v25988/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove341 v20811/EN.Certificate.ReplayGluingRows.Block092.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove368 v30307/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove403 v18616/EN.Certificate.ReplayGlui\
    ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove440 v25843/EN.Certificate.Re\
    playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove467 v19521/EN.Certif\
    icate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove490 v26735/E\
    N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove510 \
    v19510/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move535 v26724/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove554 v20937/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove582 v30754/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove615;v18213/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove241 v25635/EN.Certificate.ReplayGluingRows.Block092.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove261 v19049/EN.Certificate.ReplayGluingRows.Block09\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v26025/EN.Certificate.ReplayGluingRows\
    .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove300 v19045/EN.Certificate.ReplayGl\
    uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove323 v26014/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove341 v20820/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove369 v30318\
    /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove40\
    4 v18630/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove440 v25859/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove466 v19546/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove490 v26761/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove510 v19542/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove535 v26764/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove554 v20950/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove583 v30770/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove616;v22168/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove244 v25763/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove263 v26092/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove284 v281\
    71/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    303 v22741/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove325 v26573/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove343 v30514/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove374 v34876/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove409 v22907/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove442 v30441/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove469 v27011/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove492 v36815/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove513 v23270/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove538 v30924/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove557 v31012/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove588 v3\
    7914/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve621;v22169/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove244 v25769/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove263 v26086/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove284 v28176/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove303 v22743/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v26592/EN.Certificate.ReplayGluingRows.Block092.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove343 v30512/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove374 v34902/EN.Certificate.ReplayGlui\
    ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove409 v22906/EN.Certificate.Re\
    playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove442 v30452/EN.Certif\
    icate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove469 v27002/E\
    N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove492 \
    v36809/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move512 v23272/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove538 v30935/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove557 v31010/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove588 v37923/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove621;v22161/EN.Certificate.ReplayGluingRows.Block092.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove244 v25757/EN.Certificate.ReplayGluingRows.Block09\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove263 v26080/EN.Certificate.ReplayGluingRows\
    .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove284 v28182/EN.Certificate.ReplayGl\
    uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove303 v22728/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v26566/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove343 v30500\
    /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove37\
    4 v34903/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove409 v22899/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove442 v30435/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove469 v26996/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove493 v36795/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove512 v23258/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove538 v30912/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove557 v30993/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove588 v37896/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove621;v22148/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove244 v25742/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove263 v260\
    73/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    284 v28181/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove303 v22713/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove325 v26549/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove343 v30489/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove374 v34882/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove409 v22888/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove442 v30422/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove469 v26990/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove493 v36789/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove513 v23245/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove538 v30897/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove557 v3\
    0980/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve588 v37881/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove621;v22170/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove244 v25771/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove263 v26094/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove284 v28183/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove303 v22742/EN.Certificate.ReplayGluingRows.Block092.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v26588/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove343 v30507/EN.Certificate.ReplayGlui\
    ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove375 v34890/EN.Certificate.Re\
    playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove410 v22908/EN.Certif\
    icate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove442 v30442/E\
    N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove470 \
    v27007/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move493 v36803/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove513 v23271/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove538 v30925/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove558 v31005/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove589 v37905/EN.Certificate.ReplayGluingRows.Block092.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove622;v18244/EN.Certificate.ReplayGluingRows.Block09\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v19091/EN.Certificate.ReplayGluingRows\
    .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v25693/EN.Certificate.ReplayGl\
    uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove288 v26056/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove307 v18670/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove329 v19598\
    /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove34\
    7 v25912/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove383 v26831/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove418 v19136/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove448 v20852/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove474 v26205/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove497 v30357/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove518 v19653/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove543 v20990/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove562 v26897/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove598 v30818/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove631;v18240/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v190\
    82/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    268 v25685/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove288 v26047/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove306 v18661/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove329 v19583/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove347 v25897/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove383 v26809/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove418 v19124/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove448 v20843/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove474 v26190/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove497 v30346/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove518 v19635/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove543 v2\
    0976/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve562 v26873/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove598 v30801/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove631"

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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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

end EN.Certificate.ReplayGluingRows.Block092.Rows016From000
end
