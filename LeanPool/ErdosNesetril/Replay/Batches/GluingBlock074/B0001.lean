/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.RowLiteral
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block059.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Targets
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000

public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000




public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000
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
namespace EN.Certificate.ReplayGluingRows.Block074.Rows008From000

open EN.Certificate.ReplayGluingRows.Block074
    EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 012 starting at column 000. -/
noncomputable def Row012From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;v20711 v24040 v30118 v34251 v30118 v34251 v41385 v42015 v35527 v44999 v41701 v4552\
    8 v41701 v45528 v46429 v46589;v20712 v24041 v30119 v34252 v30126 v34260 v41387 v42019 v35523 v\
    44993 v41693 v45530 v41708 v45549 v46433 v46593;v20700 v24021 v30093 v34212 v30073 v34201 v413\
    61 v41984 v35517 v44981 v41676 v45475 v41667 v45465 v46402 v46579;v20706 v24034 v30102 v34233 \
    v30111 v34243 v41377 v41996 v35510 v44971 v41643 v45487 v41686 v45501 v46414 v46587;v10289 v13\
    486 v14671 v14856;v26097 v26207 v29716 v29782 v26310 v26370 v30014 v30057 v33334 v33438 v3615\
    3 v36197 v33372 v33516 v36266 v36318;v10301 v13514 v14682 v14836;v26075 v26185 v29713 v29779 v\
    26295 v26349 v30010 v30053 v33313 v33393 v36150 v36191 v33351 v33471 v36263 v36312;v10283 v134\
    67 v14662 v14800;v26067 v26177 v29712 v29778 v26289 v26341 v30002 v30045 v33321 v33402 v36151 \
    v36192 v33359 v33480 v36264 v36313;v26082 v26192 v29714 v29780 v26300 v26356 v30011 v30054 v33\
    327 v33410 v36152 v36193 v33365 v33488 v36265 v36314;v28436 v37041 v31379 v38800 v37212 v3729\
    8 v40975 v41040 v33311 v41140 v33560 v41173 v40983 v41253 v41581 v41691;v28439 v37048 v31379 v\
    38805 v37218 v37303 v40975 v41041 v33308 v41127 v33532 v41158 v40982 v41252 v41580 v41690;v284\
    34 v37038 v31377 v38797 v37213 v37277 v40974 v41037 v33307 v41139 v33558 v41171 v40985 v41251 \
    v41579 v41689;v28440 v37050 v31380 v38806 v37218 v37285 v40973 v41036 v33310 v41128 v33549 v41\
    159 v40984 v41250 v41578 v41688;v32599 v37067 v39126 v40927 v37237 v37376 v41215 v41306 v4112\
    8 v41922 v42113 v42250 v41247 v41972 v42493 v42619;v32602 v37059 v39131 v40926 v37229 v37325 v\
    41211 v41302 v41130 v41918 v42112 v42248 v41234 v41958 v42489 v42615;v32603 v37081 v39129 v409\
    28 v37243 v37381 v41216 v41307 v41127 v41921 v42093 v42249 v41252 v41974 v42492 v42618;v32588 \
    v37069 v39124 v40929 v37238 v37355 v41213 v41304 v41126 v41923 v42115 v42252 v41256 v41965 v42\
    491 v42617;v32605 v37083 v39133 v40930 v37243 v37363 v41214 v41305 v41132 v41922 v42114 v4225\
    1 v41259 v41963 v42490 v42616;v28546 v31425 v37255 v38959 v33349 v33638 v41235 v41326 v40972 v\
    45163 v42068 v45651 v45120 v45251 v45807 v45864;v28549 v31422 v37259 v38964 v33346 v33610 v412\
    11 v41302 v40973 v45145 v42070 v45649 v45118 v45212 v45795 v45847"

/-- Consecutive entries of Row012From000Witnesses, part 0. -/
noncomputable def Row012From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;v20711/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
    es.P\
    art0001.maskMove192 v24040/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove195 v30118/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove198 v34251/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove199 v30118/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove200 v34251/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove201 v41385/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove203 v42015/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove205 v35527/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove206 v44999/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove209 v4\
    1701/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve212 v45528/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove213 v41701/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove214 v45528/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove215 v46429/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove217 v46589/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove221;v20712/EN.Certificate.ReplayGluingRows.Block074.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove193 v24041/EN.Certificate.ReplayGluingRows.B\
    lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove196 v30119/EN.Certificate.ReplayGlui\
    ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove198 v34252/EN.Certificate.Re\
    playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove199 v30126/EN.Certif\
    icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove200 v34260/E\
    N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove201 \
    v41387/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move202 v42019/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove204 v35523/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove207 v44993/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove210 v41693/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove212 v45530/EN.Certificate.ReplayGluingRows.Block074.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove213 v41708/EN.Certificate.ReplayGluingRows.Block07\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove214 v45549/EN.Certificate.ReplayGluingRows\
    .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove215 v46433/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove216 v46593/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove220;v20700/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove194 v24021\
    /EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove19\
    7 v30093/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove198 v34212/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove199 v30073/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove200 v34201/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove201 v41361/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove203 v41984/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove205 v35517/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove208 v44981/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove211 v41676/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove212 v45475/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove213 v41667/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove214 v454\
    65/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    215 v46402/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove217 v46579/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove219;v20706/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove193 v24034/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove196 v30102/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove198 v34233/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove199 v30111/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove200 v34243/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove201 v41377/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove203 v41996/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove205 v35510/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove207 v4\
    4971/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve210 v41643/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove212 v45487/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove213 v41686/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove214 v45501/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove215 v46414/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove217 v46587/EN.Certificate.ReplayGluingRows.Block074.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove220;v10289/EN.Certificate.ReplayGluingRows.B\
    lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove46 v13486/EN.Certificate.ReplayGluin\
    gRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove60 v14671/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove106 v14856/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove164;v26097/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove224 v2\
    6207/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve244 v29716/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove267 v29782/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove283 v26310/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove301 v26370/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove325 v30014/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove342 v30057/EN.Certificate.ReplayGluingRows.Block074.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove377 v33334/EN.Certificate.ReplayGluingRows.B\
    lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove412 v33438/EN.Certificate.ReplayGlui\
    ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove438 v36153/EN.Certificate.Re\
    playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove467 v36197/EN.Certif\
    icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove486 v33372/E\
    N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove504 \
    v33516/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move526 v36266/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove543 v36318/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove580;v10301/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove46 v13514/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0000.maskMove60 v14682/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0000.maskMove106 v14836/EN.Certificate.ReplayGluingRows.Block074.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove164;v26075/EN.Certificate.ReplayGluingRows.B\
    lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove224 v26185/EN.Certificate.ReplayGlui\
    ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove244 v29713/EN.Certificate.Re\
    playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v29779/EN.Certif\
    icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove283 v26295/E\
    N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove301 \
    v26349/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move325 v30010/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove342 v30053/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove377 v33313/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove412 v33393/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove438 v36150/EN.Certificate.ReplayGluingRows.Block074.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove467 v36191/EN.Certificate.ReplayGluingRows.Block07\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove486 v33351/EN.Certificate.ReplayGluingRows\
    .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove505 v33471/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove526 v36263/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove545 v36312/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove580;v10283\
    /EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove4\
    7 v13467/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove60 v14662/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove110 v14800/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0001.maskMove165;v26067/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove224 v26177/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove244 v29712/EN.Certificate.ReplayGluingRows.Block074.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v29778/EN.Certificate.ReplayGluingRows.Block0\
    74.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove283 v26289/EN.Certificate.ReplayGluingRow\
    s.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove300 v26341/EN.Certificate.ReplayG\
    luingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v30002/EN.Certificate\
    .ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove343 v30045/EN.Cer\
    tificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove378 v3332\
    1/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove4\
    12 v33402/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.m\
    askMove438 v36151/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0003.maskMove467 v36192/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0003.maskMove486 v33359/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0003.maskMove505 v33480/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0004.maskMove526 v36264/EN.Certificate.ReplayGluingRows.Block074.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0004.maskMove545 v36313/EN.Certificate.ReplayGluingRows.Bloc\
    k074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove580;v26082/EN.Certificate.ReplayGluingR\
    ows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove224 v26192/EN.Certificate.Repla\
    yGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove244 v29714/EN.Certifica\
    te.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v29780/EN.C\
    ertificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove283 v26\
    300/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMov\
    e301 v26356/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002\
    .maskMove325 v30011/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0002.maskMove342 v30054/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0002.maskMove377 v33327/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0003.maskMove412 v33410/EN.Certificate.ReplayGluingRows.Block074.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0003.maskMove438 v36152/EN.Certificate.ReplayGluingRows.Block074.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove467 v36193/EN.Certificate.ReplayGluingRows.Bl\
    ock074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove486 v33365/EN.Certificate.ReplayGluin\
    gRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove505 v33488/EN.Certificate.Rep\
    layGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove526 v36265/EN.Certifi\
    cate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove545 v36314/EN\
    .Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove580;v\
    28436/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
    ove225 v37041/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove248 v31379/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0002.maskMove268 v38800/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0002.maskMove284 v37212/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0002.maskMove302 v37298/EN.Certificate.ReplayGluingRows.Block074.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v40975/EN.Certificate.ReplayGluingRows.Block074\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove344 v41040/EN.Certificate.ReplayGluingRows.\
    Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove379 v33311/EN.Certificate.ReplayGlu\
    ingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove413 v41140/EN.Certificate.R\
    eplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove441 v33560/EN.Certi\
    ficate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove469 v41173/\
    EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove48\
    8 v40983/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove507 v41253/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove527 v41581/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove548 v41691/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove582;v28439/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove225 v37048/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove247 v31379/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v38805/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove284 v37218/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove302 v37303/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v40975/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove345 v410\
    41/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    379 v33308/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove413 v41127/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove441 v33532/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove469 v41158/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove488 v40982/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove507 v41252/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove527 v41580/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove548 v41690/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove582"

/-- Consecutive entries of Row012From000Witnesses, part 1. -/
noncomputable def Row012From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v28434/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove225 v37038/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove247 v31377/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v3\
    8797/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve284 v37213/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove304 v37277/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove326 v40974/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove344 v41037/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove379 v33307/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove413 v41139/EN.Certificate.ReplayGluingRows.Block074.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove441 v33558/EN.Certificate.ReplayGluingRows.B\
    lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove469 v41171/EN.Certificate.ReplayGlui\
    ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove488 v40985/EN.Certificate.Re\
    playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove507 v41251/EN.Certif\
    icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove527 v41579/E\
    N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove548 \
    v41689/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move582;v28440/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove225 v37050/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove247 v31380/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove269 v38806/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove284 v37218/EN.Certificate.ReplayGluingRows.Block074.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove305 v37285/EN.Certificate.ReplayGluingRows.Block07\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v40973/EN.Certificate.ReplayGluingRows\
    .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove344 v41036/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove379 v33310/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove413 v41128/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove442 v33549\
    /EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove46\
    9 v41159/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove489 v40984/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove507 v41250/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove527 v41578/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove548 v41688/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove582;v32599/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v37067/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove249 v39126/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 v40927/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove286 v37237/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove306 v37376/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove327 v412\
    15/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    346 v41306/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove380 v41128/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove416 v41922/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove446 v42113/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove471 v42250/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove490 v41247/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove508 v41972/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove528 v42493/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove550 v42619/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove583;v32602/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v37059/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove249 v3\
    9131/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve270 v40926/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove286 v37229/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove306 v37325/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove327 v41211/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove346 v41302/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove380 v41130/EN.Certificate.ReplayGluingRows.Block074.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove416 v41918/EN.Certificate.ReplayGluingRows.B\
    lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove443 v42112/EN.Certificate.ReplayGlui\
    ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove471 v42248/EN.Certificate.Re\
    playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove490 v41234/EN.Certif\
    icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove508 v41958/E\
    N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove528 \
    v42489/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move550 v42615/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove583;v32603/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove226 v37081/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove249 v39129/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove270 v40928/EN.Certificate.ReplayGluingRows.Block074.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove286 v37243/EN.Certificate.ReplayGluingRows.Block07\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove306 v37381/EN.Certificate.ReplayGluingRows\
    .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove327 v41216/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove346 v41307/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove380 v41127/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove416 v41921\
    /EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove44\
    6 v42093/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove470 v42249/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove490 v41252/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove508 v41974/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove529 v42492/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove550 v42618/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove583;v32588/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v37069/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove250 v39124/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 v40929/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove286 v37238/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove308 v373\
    55/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    327 v41213/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove346 v41304/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove380 v41126/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove415 v41923/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove446 v42115/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove471 v42252/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove490 v41256/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove508 v41965/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove528 v42491/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove550 v42617/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove583;v32605/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v3\
    7083/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve250 v39133/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove270 v40930/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove286 v37243/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove309 v37363/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove327 v41214/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove346 v41305/EN.Certificate.ReplayGluingRows.Block074.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove380 v41132/EN.Certificate.ReplayGluingRows.B\
    lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove416 v41922/EN.Certificate.ReplayGlui\
    ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove447 v42114/EN.Certificate.Re\
    playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove471 v42251/EN.Certif\
    icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove490 v41259/E\
    N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove508 \
    v41963/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move529 v42490/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove550 v42616/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove583;v28546/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove227 v31425/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove251 v37255/EN.Certificate.ReplayGluingRows.Block074.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove271 v38959/EN.Certificate.ReplayGluingRows.Block07\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove288 v33349/EN.Certificate.ReplayGluingRows\
    .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove310 v33638/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove328 v41235/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove347 v41326/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove381 v40972\
    /EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove42\
    0 v45163/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove450 v42068/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove473 v45651/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove492 v45120/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove509 v45251/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove530 v45807/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove551 v45864/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove584;v28549/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove227 v31422/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v37259/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove271 v38964/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove288 v333\
    46/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    310 v33610/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove328 v41211/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove347 v41302/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove381 v40973/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove419 v45145/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove449 v42070/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove472 v45649/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove492 v45118/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove512 v45212/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove530 v45795/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove552 v45847/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove584"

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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
    ";;;;;;;;;;;;;v20716 v24046 v30131 v34266 v30131 v34266 v41393 v42031 v35522 v44994 v4169\
      5 v45556 v41695 v45556 v46448 v46599;v20701 v24022 v30096 v34215 v30074 v34202 v41363 v4\
      1988 v35515 v44979 v41678 v45481 v41665 v45467 v46406 v46582;v20708 v24036 v30105 v3423\
      6 v30112 v34244 v41379 v42000 v35509 v44972 v41645 v45493 v41684 v45503 v46418 v46592;v1\
      0320 v13541 v14667 v14879;v26099 v26209 v29752 v29818 v26314 v26380 v30023 v30066 v3332\
      2 v33424 v36163 v36214 v33360 v33502 v36280 v36341;v10334 v13594 v14672 v14857;v26077 v2\
      6187 v29743 v29809 v26297 v26353 v30014 v30057 v33309 v33389 v36157 v36201 v33347 v3346\
      7 v36274 v36328;v10315 v13528 v14656 v14825;v26069 v26179 v29738 v29804 v26291 v26345 v3\
      0007 v30050 v33317 v33398 v36161 v36206 v33355 v33476 v36278 v36333;v26084 v26194 v2974\
      7 v29813 v26302 v26360 v30019 v30062 v33318 v33406 v36162 v36207 v33356 v33484 v36279 v3\
      6334;v28451 v37042 v31388 v38810 v37211 v37300 v40989 v41065 v33319 v41132 v33566 v4118\
      3 v40966 v41227 v41573 v41717;v28454 v37053 v31385 v38821 v37217 v37305 v40988 v41066 v3\
      3309 v41131 v33533 v41162 v40965 v41226 v41572 v41716;v28443 v37039 v31383 v38808 v3721\
      4 v37279 v40987 v41057 v33316 v41134 v33564 v41181 v40969 v41225 v41575 v41715;v28455 v3\
      7054 v31386 v38822 v37219 v37287 v40983 v41052 v33318 v41133 v33550 v41164 v40970 v4122\
      4 v41574 v41714;v32607 v37068 v39145 v40946 v37236 v37378 v41257 v41348 v41123 v41910 v4\
      2125 v42262 v41203 v41946 v42484 v42649;v32610 v37060 v39150 v40941 v37228 v37327 v4123\
      5 v41326 v41123 v41909 v42125 v42260 v41201 v41941 v42482 v42645;v32611 v37082 v39148 v4\
      0950 v37242 v37383 v41260 v41351 v41123 v41910 v42094 v42261 v41204 v41947 v42483 v42648\
      \x3bv32589 v37070 v39135 v40947 v37239 v37357 v41248 v41339 v41122 v41912 v42124 v42264 \
      v41205 v41943 v42486 v42647;v32613 v37084 v39152 v40951 v37244 v37365 v41253 v41344 v411\
      24 v41913 v42117 v42263 v41206 v41944 v42485 v42646;v28561 v31434 v37282 v38989 v33357 v\
      33644 v41257 v41348 v40964 v45157 v42075 v45680 v45114 v45233 v45789 v45878;v28564 v3143\
      1 v37286 v38994 v33347 v33611 v41215 v41306 v40965 v45142 v42077 v45673 v45112 v45209 v4\
      5788 v45851"

/-- Consecutive entries of Row013From000Witnesses, part 0. -/
noncomputable def Row013From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;v20716/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMo\
    ves.\
    Part0001.maskMove192 v24046/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove195 v30131/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove198 v34266/EN.Certificate.ReplayGluingRows.Block074.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0001.maskMove199 v30131/EN.Certificate.ReplayGluingRows.Block074.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove200 v34266/EN.Certificate.ReplayGluingRows.Bl\
    ock074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove201 v41393/EN.Certificate.ReplayGluin\
    gRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove203 v42031/EN.Certificate.Rep\
    layGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove205 v35522/EN.Certifi\
    cate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove206 v44994/EN\
    .Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove209 v\
    41695/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
    ove212 v45556/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove213 v41695/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0001.maskMove214 v45556/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0001.maskMove215 v46448/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove217 v46599/EN.Certificate.ReplayGluingRows.Block074.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove219;v20701/EN.Certificate.ReplayGluingRows.Block074\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove194 v24022/EN.Certificate.ReplayGluingRows.\
    Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove197 v30096/EN.Certificate.ReplayGlu\
    ingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove198 v34215/EN.Certificate.R\
    eplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove199 v30074/EN.Certi\
    ficate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove200 v34202/\
    EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove20\
    1 v41363/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove203 v41988/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove205 v35515/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove208 v44979/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove211 v41678/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove212 v45481/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove213 v41665/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove214 v45467/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove215 v46406/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove217 v46582/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove219;v20708/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove193 v240\
    36/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    196 v30105/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove198 v34236/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove199 v30112/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove200 v34244/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove201 v41379/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove203 v42000/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove205 v35509/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove207 v44972/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove210 v41645/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove212 v45493/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove213 v41684/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove214 v4\
    5503/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve215 v46418/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove217 v46592/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove219;v10320/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove46 v13541/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove61 v14667/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove106 v14879/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove164;v26099/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove224 v26209/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove244 v29752/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v29818/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove283 v26314/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove300 v2\
    6380/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve325 v30023/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove342 v30066/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove377 v33322/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove411 v33424/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove438 v36163/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove465 v36214/EN.Certificate.ReplayGluingRows.Block074.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove486 v33360/EN.Certificate.ReplayGluingRows.B\
    lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove504 v33502/EN.Certificate.ReplayGlui\
    ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove526 v36280/EN.Certificate.Re\
    playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove543 v36341/EN.Certif\
    icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove580;v10334/E\
    N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove46 v\
    13594/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove60 v14672/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove109 v14857/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove165;v26077/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove224 v26187/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove244 v29743/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v29809/EN.Certificate.ReplayGluingRows.Block074.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove283 v26297/EN.Certificate.ReplayGluingRows.B\
    lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove301 v26353/EN.Certificate.ReplayGlui\
    ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v30014/EN.Certificate.Re\
    playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove343 v30057/EN.Certif\
    icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove378 v33309/E\
    N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove412 \
    v33389/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move438 v36157/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove467 v36201/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove486 v33347/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove505 v33467/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove526 v36274/EN.Certificate.ReplayGluingRows.Block074.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove545 v36328/EN.Certificate.ReplayGluingRows.Block07\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove580;v10315/EN.Certificate.ReplayGluingRows\
    .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove46 v13528/EN.Certificate.ReplayGlu\
    ingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove60 v14656/EN.Certificate.Re\
    playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove108 v14825/EN.Certif\
    icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove165;v26069/E\
    N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove224 \
    v26179/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move244 v29738/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove267 v29804/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove283 v26291/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove300 v26345/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove325 v30007/EN.Certificate.ReplayGluingRows.Block074.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove343 v30050/EN.Certificate.ReplayGluingRows.Block07\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove378 v33317/EN.Certificate.ReplayGluingRows\
    .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove412 v33398/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove438 v36161/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove467 v36206/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove486 v33355\
    /EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove50\
    4 v33476/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove526 v36278/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove543 v36333/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove580;v26084/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove224 v26194/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove244 v29747/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v29813/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove283 v26302/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove301 v26360/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v30019/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove343 v30062/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove378 v333\
    18/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    411 v33406/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove438 v36162/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove468 v36207/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove487 v33356/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove504 v33484/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove526 v36279/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove543 v36334/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove581;v28451/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove225 v37042/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v31388/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v38810/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove285 v3\
    7211/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve302 v37300/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove326 v40989/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove345 v41065/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove379 v33319/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove413 v41132/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove439 v33566/EN.Certificate.ReplayGluingRows.Block074.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove469 v41183/EN.Certificate.ReplayGluingRows.B\
    lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove488 v40966/EN.Certificate.ReplayGlui\
    ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove506 v41227/EN.Certificate.Re\
    playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove527 v41573/EN.Certif\
    icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove547 v41717/E\
    N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove582;\
    v28454/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move225 v37053/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove247 v31385/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove269 v38821/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove284 v37217/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove303 v37305/EN.Certificate.ReplayGluingRows.Block074.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v40988/EN.Certificate.ReplayGluingRows.Block07\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove345 v41066/EN.Certificate.ReplayGluingRows\
    .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove379 v33309/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove414 v41131/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove441 v33533/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove469 v41162\
    /EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove48\
    8 v40965/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove506 v41226/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove527 v41572/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove547 v41716/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove582;v28443/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove225 v37039/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove247 v31383/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v38808/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove284 v37214/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove304 v37279/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v40987/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove345 v410\
    57/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    379 v33316/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove413 v41134/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove439 v33564/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove469 v41181/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove488 v40969/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove506 v41225/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove527 v41575/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove547 v41715/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove582"

/-- Consecutive entries of Row013From000Witnesses, part 1. -/
noncomputable def Row013From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v28455/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove225 v37054/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove247 v31386/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v3\
    8822/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve284 v37219/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove305 v37287/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove326 v40983/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove344 v41052/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove379 v33318/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove413 v41133/EN.Certificate.ReplayGluingRows.Block074.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove442 v33550/EN.Certificate.ReplayGluingRows.B\
    lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove469 v41164/EN.Certificate.ReplayGlui\
    ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove489 v40970/EN.Certificate.Re\
    playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove506 v41224/EN.Certif\
    icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove527 v41574/E\
    N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove547 \
    v41714/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move582;v32607/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove226 v37068/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove249 v39145/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove270 v40946/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove286 v37236/EN.Certificate.ReplayGluingRows.Block074.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove306 v37378/EN.Certificate.ReplayGluingRows.Block07\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove327 v41257/EN.Certificate.ReplayGluingRows\
    .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove346 v41348/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove380 v41123/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove415 v41910/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove443 v42125\
    /EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove47\
    0 v42262/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove490 v41203/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove508 v41946/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove528 v42484/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove549 v42649/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove583;v32610/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v37060/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove249 v39150/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 v40941/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove286 v37228/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove307 v37327/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove327 v412\
    35/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    346 v41326/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove380 v41123/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove417 v41909/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove443 v42125/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove471 v42260/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove490 v41201/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove508 v41941/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove528 v42482/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove549 v42645/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove583;v32611/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v37082/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove249 v3\
    9148/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve270 v40950/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove286 v37242/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove307 v37383/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove327 v41260/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove346 v41351/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove380 v41123/EN.Certificate.ReplayGluingRows.Block074.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove416 v41910/EN.Certificate.ReplayGluingRows.B\
    lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove444 v42094/EN.Certificate.ReplayGlui\
    ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove470 v42261/EN.Certificate.Re\
    playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove490 v41204/EN.Certif\
    icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove508 v41947/E\
    N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove528 \
    v42483/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move549 v42648/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove583;v32589/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove226 v37070/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove250 v39135/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove270 v40947/EN.Certificate.ReplayGluingRows.Block074.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove287 v37239/EN.Certificate.ReplayGluingRows.Block07\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove308 v37357/EN.Certificate.ReplayGluingRows\
    .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove327 v41248/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove346 v41339/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove380 v41122/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove415 v41912\
    /EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove44\
    3 v42124/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove470 v42264/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove490 v41205/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove508 v41943/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove528 v42486/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove549 v42647/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove583;v32613/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v37084/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove250 v39152/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 v40951/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove287 v37244/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove309 v373\
    65/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    327 v41253/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove346 v41344/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove380 v41124/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove417 v41913/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove443 v42117/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove470 v42263/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove490 v41206/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove508 v41944/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove528 v42485/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove549 v42646/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove583;v28561/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove227 v3\
    1434/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve251 v37282/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove271 v38989/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove288 v33357/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove310 v33644/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove328 v41257/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove347 v41348/EN.Certificate.ReplayGluingRows.Block074.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove381 v40964/EN.Certificate.ReplayGluingRows.B\
    lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove419 v45157/EN.Certificate.ReplayGlui\
    ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove449 v42075/EN.Certificate.Re\
    playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove472 v45680/EN.Certif\
    icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove492 v45114/E\
    N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove509 \
    v45233/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move530 v45789/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove551 v45878/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove584;v28564/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove227 v31431/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove251 v37286/EN.Certificate.ReplayGluingRows.Block074.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove271 v38994/EN.Certificate.ReplayGluingRows.Block07\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove288 v33347/EN.Certificate.ReplayGluingRows\
    .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove311 v33611/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove328 v41215/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove347 v41306/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove381 v40965\
    /EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove41\
    9 v45142/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove449 v42077/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove472 v45673/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove492 v45112/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove510 v45209/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove530 v45788/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove551 v45851/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove584"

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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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

end EN.Certificate.ReplayGluingRows.Block074.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block074.Rows008From000

open EN.Certificate.ReplayGluingRows.Block074
    EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 014 starting at column 000. -/
noncomputable def Row014From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;v20697 v24017 v30069 v34196 v30069 v34196 v41356 v41976 v35514 v44977 v4166\
      3 v45457 v41663 v45457 v46395 v46575;v20698 v24019 v30070 v34198 v30092 v34211 v41359 v4\
      1978 v35507 v44967 v41639 v45458 v41674 v45472 v46397 v46577;v10361 v13468 v14657 v14778\
      \x3bv26087 v26197 v29707 v29773 v26305 v26365 v29998 v30041 v33332 v33433 v36147 v36181 \
      v33370 v33511 v36259 v36300;v10394 v13515 v14674 v14750;v26072 v26182 v29704 v29770 v262\
      94 v26348 v29993 v30036 v33311 v33391 v36143 v36177 v33349 v33469 v36255 v36296;v10328 v\
      13487 v14669 v14757;v26064 v26174 v29703 v29769 v26286 v26340 v29994 v30037 v33319 v3340\
      0 v36144 v36178 v33357 v33478 v36256 v36297;v26079 v26189 v29705 v29771 v26299 v26355 v2\
      9995 v30038 v33325 v33408 v36144 v36178 v33363 v33486 v36256 v36297;v28458 v37038 v3139\
      2 v38797 v37214 v37297 v40969 v41023 v33330 v41139 v33575 v41171 v40987 v41248 v41575 v4\
      1682;v28465 v37050 v31395 v38806 v37219 v37302 v40970 v41024 v33311 v41128 v33535 v4115\
      9 v40983 v41247 v41574 v41681;v28445 v37041 v31384 v38800 v37211 v37276 v40966 v41020 v3\
      3326 v41140 v33570 v41173 v40989 v41246 v41573 v41680;v28466 v37048 v31396 v38805 v3721\
      7 v37284 v40965 v41019 v33325 v41127 v33552 v41158 v40988 v41245 v41572 v41679;v32615 v3\
      7069 v39154 v40929 v37239 v37375 v41205 v41296 v41139 v41923 v42120 v42252 v41248 v4197\
      1 v42486 v42609;v32623 v37059 v39165 v40926 v37228 v37324 v41201 v41292 v41140 v41918 v4\
      2119 v42248 v41235 v41957 v42482 v42605;v32624 v37083 v39163 v40930 v37244 v37380 v4120\
      6 v41297 v41140 v41922 v42099 v42251 v41253 v41972 v42485 v42608;v32591 v37067 v39137 v4\
      0927 v37236 v37354 v41203 v41294 v41132 v41922 v42122 v42250 v41257 v41964 v42484 v42607\
      \x3bv32626 v37081 v39167 v40928 v37242 v37362 v41204 v41295 v41142 v41921 v42121 v42249 \
      v41260 v41962 v42483 v42606;v28568 v31464 v37289 v38997 v33368 v33653 v41242 v41333 v409\
      78 v45152 v42081 v45641 v45127 v45258 v45803 v45857;v28575 v31454 v37293 v39002 v33349 v\
      33613 v41212 v41303 v40983 v45147 v42086 v45639 v45120 v45214 v45794 v45846"

/-- Consecutive entries of Row014From000Witnesses, part 0. -/
noncomputable def Row014From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;v20697/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves\
    .Part0001.maskMove192 v24017/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove195 v30069/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove198 v34196/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove199 v30069/EN.Certificate.ReplayGluingRows.Block074.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove200 v34196/EN.Certificate.ReplayGluingRows.B\
    lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove201 v41356/EN.Certificate.ReplayGlui\
    ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove203 v41976/EN.Certificate.Re\
    playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove205 v35514/EN.Certif\
    icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove206 v44977/E\
    N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove209 \
    v41663/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move212 v45457/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove213 v41663/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove214 v45457/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove215 v46395/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove217 v46575/EN.Certificate.ReplayGluingRows.Block074.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove219;v20698/EN.Certificate.ReplayGluingRows.Block07\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove193 v24019/EN.Certificate.ReplayGluingRows\
    .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove196 v30070/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove198 v34198/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove199 v30092/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove200 v34211\
    /EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove20\
    1 v41359/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove202 v41978/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove204 v35507/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove207 v44967/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove210 v41639/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove212 v45458/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove213 v41674/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove214 v45472/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove215 v46397/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove216 v46577/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove218;v10361/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove47 v1346\
    8/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove6\
    1 v14657/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove111 v14778/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove164;v26087/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove224 v26197/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove244 v29707/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove267 v29773/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove283 v26305/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove300 v26365/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v29998/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove342 v30041/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove377 v33332/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove412 v334\
    33/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    438 v36147/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove467 v36181/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove486 v33370/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove505 v33511/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove526 v36259/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove545 v36300/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove580;v10394/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove47 v13515/EN.Certificate.ReplayGluingR\
    ows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove61 v14674/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove113 v14750/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove164;v26072/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove224 v261\
    82/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    244 v29704/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove267 v29770/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove283 v26294/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove301 v26348/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove325 v29993/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove342 v30036/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove377 v33311/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove412 v33391/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove438 v36143/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove467 v36177/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove486 v33349/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove505 v3\
    3469/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve526 v36255/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove545 v36296/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove580;v10328/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove47 v13487/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove61 v14669/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove112 v14757/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove164;v26064/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove224 v26174/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove244 v29703/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v29769/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove283 v26286/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove300 v2\
    6340/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve325 v29994/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove342 v30037/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove377 v33319/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove412 v33400/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove438 v36144/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove467 v36178/EN.Certificate.ReplayGluingRows.Block074.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove486 v33357/EN.Certificate.ReplayGluingRows.B\
    lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove505 v33478/EN.Certificate.ReplayGlui\
    ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove526 v36256/EN.Certificate.Re\
    playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove545 v36297/EN.Certif\
    icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove580;v26079/E\
    N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove224 \
    v26189/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move244 v29705/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove267 v29771/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove283 v26299/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove301 v26355/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove325 v29995/EN.Certificate.ReplayGluingRows.Block074.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove342 v30038/EN.Certificate.ReplayGluingRows.Block07\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove377 v33325/EN.Certificate.ReplayGluingRows\
    .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove412 v33408/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove438 v36144/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove468 v36178/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove487 v33363\
    /EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove50\
    5 v33486/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove526 v36256/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove546 v36297/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove581;v28458/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove225 v37038/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove248 v31392/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v38797/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove285 v37214/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove302 v37297/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v40969/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove344 v41023/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove379 v333\
    30/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    413 v41139/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove442 v33575/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove469 v41171/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove489 v40987/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove507 v41248/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove527 v41575/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove548 v41682/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove582;v28465/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove225 v37050/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v31395/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v38806/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove285 v3\
    7219/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve303 v37302/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove326 v40970/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove344 v41024/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove379 v33311/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove414 v41128/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove441 v33535/EN.Certificate.ReplayGluingRows.Block074.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove469 v41159/EN.Certificate.ReplayGluingRows.B\
    lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove488 v40983/EN.Certificate.ReplayGlui\
    ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove506 v41247/EN.Certificate.Re\
    playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove527 v41574/EN.Certif\
    icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove548 v41681/E\
    N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove582;\
    v28445/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move225 v37041/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove247 v31384/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove268 v38800/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove285 v37211/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove304 v37276/EN.Certificate.ReplayGluingRows.Block074.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v40966/EN.Certificate.ReplayGluingRows.Block07\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove344 v41020/EN.Certificate.ReplayGluingRows\
    .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove379 v33326/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove413 v41140/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove442 v33570/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove469 v41173\
    /EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove48\
    9 v40989/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove507 v41246/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove527 v41573/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove548 v41680/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove582;v28466/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove225 v37048/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v31396/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v38805/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove285 v37217/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove305 v37284/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v40965/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove344 v410\
    19/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    379 v33325/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove414 v41127/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove442 v33552/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove469 v41158/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove489 v40988/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove507 v41245/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove527 v41572/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove548 v41679/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove582"

/-- Consecutive entries of Row014From000Witnesses, part 1. -/
noncomputable def Row014From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v32615/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v37069/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove249 v39154/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 v4\
    0929/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve287 v37239/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove306 v37375/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove327 v41205/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove346 v41296/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove380 v41139/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove415 v41923/EN.Certificate.ReplayGluingRows.Block074.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove448 v42120/EN.Certificate.ReplayGluingRows.B\
    lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove471 v42252/EN.Certificate.ReplayGlui\
    ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove491 v41248/EN.Certificate.Re\
    playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove508 v41971/EN.Certif\
    icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove529 v42486/E\
    N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove550 \
    v42609/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move583;v32623/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove226 v37059/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove250 v39165/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove270 v40926/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove287 v37228/EN.Certificate.ReplayGluingRows.Block074.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove309 v37324/EN.Certificate.ReplayGluingRows.Block07\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove327 v41201/EN.Certificate.ReplayGluingRows\
    .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove346 v41292/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove380 v41140/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove417 v41918/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove445 v42119\
    /EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove47\
    1 v42248/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove491 v41235/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove508 v41957/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove528 v42482/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove550 v42605/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove583;v32624/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v37083/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove249 v39163/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 v40930/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove287 v37244/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove307 v37380/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove327 v412\
    06/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    346 v41297/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove380 v41140/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove416 v41922/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove444 v42099/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove470 v42251/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove491 v41253/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove508 v41972/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove529 v42485/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove550 v42608/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove583;v32591/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v37067/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove250 v3\
    9137/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve270 v40927/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove287 v37236/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove308 v37354/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove327 v41203/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove346 v41294/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove380 v41132/EN.Certificate.ReplayGluingRows.Block074.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove415 v41922/EN.Certificate.ReplayGluingRows.B\
    lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove448 v42122/EN.Certificate.ReplayGlui\
    ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove471 v42250/EN.Certificate.Re\
    playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove491 v41257/EN.Certif\
    icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove508 v41964/E\
    N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove528 \
    v42484/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move550 v42607/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove583;v32626/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove226 v37081/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove250 v39167/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove270 v40928/EN.Certificate.ReplayGluingRows.Block074.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove287 v37242/EN.Certificate.ReplayGluingRows.Block07\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove309 v37362/EN.Certificate.ReplayGluingRows\
    .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove327 v41204/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove346 v41295/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove380 v41142/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove417 v41921\
    /EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove44\
    8 v42121/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove470 v42249/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove491 v41260/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove508 v41962/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove529 v42483/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove550 v42606/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove583;v28568/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove227 v31464/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v37289/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove271 v38997/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove288 v33368/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove310 v336\
    53/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    328 v41242/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove347 v41333/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove381 v40978/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove420 v45152/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove450 v42081/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove473 v45641/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove492 v45127/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove512 v45258/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove530 v45803/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove552 v45857/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove584;v28575/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove227 v3\
    1454/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve251 v37293/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove271 v39002/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove288 v33349/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove311 v33613/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove328 v41212/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove347 v41303/EN.Certificate.ReplayGluingRows.Block074.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove381 v40983/EN.Certificate.ReplayGluingRows.B\
    lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove419 v45147/EN.Certificate.ReplayGlui\
    ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove449 v42086/EN.Certificate.Re\
    playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove473 v45639/EN.Certif\
    icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove492 v45120/E\
    N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove513 \
    v45214/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move530 v45794/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove552 v45846/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove584"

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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      41 v45484 v41641 v45484 v46409 v46584;v10368 v13529 v14663 v14868;v26092 v26202 v29749 v\
      29815 v26308 v26377 v30021 v30064 v33314 v33418 v36158 v36211 v33352 v33496 v36275 v3633\
      8;v10407 v13595 v14682 v14843;v26073 v26183 v29741 v29807 v26295 v26351 v30012 v30055 v3\
      3308 v33388 v36156 v36200 v33346 v33466 v36273 v36327;v10335 v13540 v14673 v14811;v2606\
      5 v26175 v29736 v29802 v26287 v26343 v30005 v30048 v33309 v33397 v36157 v36205 v33347 v3\
      3475 v36274 v36332;v26080 v26190 v29745 v29811 v26300 v26358 v30017 v30060 v33310 v3340\
      5 v36157 v36205 v33348 v33483 v36274 v36332;v28459 v37039 v31399 v38808 v37213 v37299 v4\
      0985 v41062 v33331 v41134 v33579 v41181 v40974 v41218 v41579 v41712;v28469 v37054 v3140\
      1 v38822 v37218 v37304 v40984 v41063 v33313 v41133 v33537 v41164 v40973 v41217 v41578 v4\
      1711;v28446 v37042 v31386 v38810 v37212 v37278 v40983 v41056 v33327 v41132 v33572 v4118\
      3 v40975 v41216 v41581 v41710;v28470 v37053 v31404 v38821 v37218 v37286 v40982 v41051 v3\
      3327 v41131 v33554 v41162 v40975 v41215 v41580 v41709;v32616 v37070 v39155 v40947 v3723\
      8 v37377 v41256 v41347 v41129 v41912 v42128 v42264 v41213 v41937 v42491 v42643;v32628 v3\
      7060 v39171 v40941 v37229 v37326 v41234 v41325 v41127 v41909 v42127 v42260 v41211 v4193\
      4 v42489 v42639;v32629 v37084 v39169 v40951 v37243 v37382 v41259 v41350 v41130 v41913 v4\
      2100 v42263 v41214 v41938 v42490 v42642;v32592 v37068 v39138 v40946 v37237 v37356 v4124\
      7 v41338 v41131 v41910 v42129 v42262 v41215 v41935 v42493 v42641;v32631 v37082 v39173 v4\
      0950 v37243 v37364 v41252 v41343 v41132 v41910 v42122 v42261 v41216 v41935 v42492 v42640\
      \x3bv28569 v31468 v37296 v39005 v33369 v33657 v41262 v41353 v40977 v45159 v42082 v45676 \
      v45121 v45240 v45798 v45874;v28579 v31456 v37304 v39015 v33351 v33615 v41217 v41308 v409\
      82 v45143 v42088 v45671 v45118 v45210 v45797 v45849"

/-- Consecutive entries of Row015From000Witnesses, part 0. -/
noncomputable def Row015From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;;v20705/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mask\
    Move\
    s.Part0001.maskMove192 v24033/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0001.maskMove195 v30101/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove198 v34232/EN.Certificate.ReplayGluingRows.Block074.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove199 v30101/EN.Certificate.ReplayGluingRows.Block074\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove200 v34232/EN.Certificate.ReplayGluingRows.\
    Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove201 v41375/EN.Certificate.ReplayGlu\
    ingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove203 v41990/EN.Certificate.R\
    eplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove205 v35506/EN.Certi\
    ficate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove206 v44969/\
    EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove20\
    9 v41641/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove212 v45484/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove213 v41641/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove214 v45484/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove215 v46409/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove217 v46584/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove219;v10368/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove47 v13529/EN.Certificate.ReplayGluingRow\
    s.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove61 v14663/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove111 v14868/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove165;v26092/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove224 v26202\
    /EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove24\
    4 v29749/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove267 v29815/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove283 v26308/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove300 v26377/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove325 v30021/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove343 v30064/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove378 v33314/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove411 v33418/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove438 v36158/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove465 v36211/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove486 v33352/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove504 v334\
    96/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    526 v36275/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove543 v36338/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove580;v10407/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove46 v13595/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove61 v14682/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove107 v14843/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove165;v26073/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove224 v26183/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove244 v29741/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v29807/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove283 v26295/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove300 v263\
    51/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    325 v30012/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove343 v30055/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove378 v33308/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove412 v33388/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove438 v36156/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove467 v36200/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove486 v33346/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove504 v33466/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove526 v36273/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove543 v36327/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove580;v10335/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove47 v13\
    540/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
    e60 v14673/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove110 v14811/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove165;v26065/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove224 v26175/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove244 v29736/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove267 v29802/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove283 v26287/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove300 v26343/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v30005/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove343 v30048/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove378 v33309/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove411 v3\
    3397/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve438 v36157/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove465 v36205/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove486 v33347/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove504 v33475/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove526 v36274/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove543 v36332/EN.Certificate.ReplayGluingRows.Block074.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove580;v26080/EN.Certificate.ReplayGluingRows.B\
    lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove224 v26190/EN.Certificate.ReplayGlui\
    ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove244 v29745/EN.Certificate.Re\
    playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v29811/EN.Certif\
    icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove283 v26300/E\
    N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove300 \
    v26358/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move325 v30017/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove343 v30060/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove378 v33310/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove411 v33405/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove438 v36157/EN.Certificate.ReplayGluingRows.Block074.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove466 v36205/EN.Certificate.ReplayGluingRows.Block07\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove487 v33348/EN.Certificate.ReplayGluingRows\
    .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove504 v33483/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove526 v36274/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove544 v36332/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove581;v28459\
    /EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove22\
    5 v37039/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove248 v31399/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove268 v38808/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove285 v37213/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove302 v37299/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove326 v40985/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove345 v41062/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove379 v33331/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove413 v41134/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove440 v33579/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove469 v41181/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove489 v409\
    74/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    506 v41218/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove527 v41579/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove547 v41712/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove582;v28469/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove225 v37054/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove248 v31401/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v38822/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove285 v37218/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove303 v37304/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v40984/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove345 v41063/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove379 v3\
    3313/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve414 v41133/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove441 v33537/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove469 v41164/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove488 v40973/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove506 v41217/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove527 v41578/EN.Certificate.ReplayGluingRows.Block074.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove547 v41711/EN.Certificate.ReplayGluingRows.B\
    lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove582;v28446/EN.Certificate.ReplayGlui\
    ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove225 v37042/EN.Certificate.Re\
    playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove247 v31386/EN.Certif\
    icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v38810/E\
    N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove284 \
    v37212/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move304 v37278/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove326 v40983/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove345 v41056/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove379 v33327/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove413 v41132/EN.Certificate.ReplayGluingRows.Block074.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove440 v33572/EN.Certificate.ReplayGluingRows.Block07\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove469 v41183/EN.Certificate.ReplayGluingRows\
    .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove489 v40975/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove506 v41216/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove527 v41581/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove547 v41710\
    /EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove58\
    2;v28470/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove225 v37053/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove248 v31404/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove268 v38821/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove285 v37218/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove304 v37286/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v40982/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove345 v41051/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove379 v33327/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove414 v41131/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove442 v33554/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove469 v411\
    62/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    489 v40975/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove507 v41215/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove527 v41580/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove547 v41709/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove582;v32616/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove226 v37070/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove249 v39155/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 v40947/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove286 v37238/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove306 v37377/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove327 v41256/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove346 v4\
    1347/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve380 v41129/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove417 v41912/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove445 v42128/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove471 v42264/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove491 v41213/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove508 v41937/EN.Certificate.ReplayGluingRows.Block074.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove528 v42491/EN.Certificate.ReplayGluingRows.B\
    lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove549 v42643/EN.Certificate.ReplayGlui\
    ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove583"

/-- Consecutive entries of Row015From000Witnesses, part 1. -/
noncomputable def Row015From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v32628/EN.Certificate.Re\
    playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v37060/EN.Certif\
    icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove250 v39171/E\
    N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 \
    v40941/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move287 v37229/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove307 v37326/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove327 v41234/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove346 v41325/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove380 v41127/EN.Certificate.ReplayGluingRows.Block074.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove417 v41909/EN.Certificate.ReplayGluingRows.Block07\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove445 v42127/EN.Certificate.ReplayGluingRows\
    .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove471 v42260/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove491 v41211/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove508 v41934/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove528 v42489\
    /EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove54\
    9 v42639/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove583;v32629/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove226 v37084/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove249 v39169/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove270 v40951/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove286 v37243/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove307 v37382/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove327 v41259/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove346 v41350/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove380 v41130/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove417 v41913/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove445 v421\
    00/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    470 v42263/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove491 v41214/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove508 v41938/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove528 v42490/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove549 v42642/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove583;v32592/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v37068/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove250 v39138/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 v40946/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove287 v37237/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove308 v37356/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove327 v4\
    1247/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve346 v41338/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove380 v41131/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove417 v41910/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove445 v42129/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove470 v42262/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove491 v41215/EN.Certificate.ReplayGluingRows.Block074.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove508 v41935/EN.Certificate.ReplayGluingRows.B\
    lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove528 v42493/EN.Certificate.ReplayGlui\
    ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove549 v42641/EN.Certificate.Re\
    playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove583;v32631/EN.Certif\
    icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v37082/E\
    N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove250 \
    v39173/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move270 v40950/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove287 v37243/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove308 v37364/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove327 v41252/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove346 v41343/EN.Certificate.ReplayGluingRows.Block074.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove380 v41132/EN.Certificate.ReplayGluingRows.Block07\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove417 v41910/EN.Certificate.ReplayGluingRows\
    .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove447 v42122/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove470 v42261/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove491 v41216/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove508 v41935\
    /EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove52\
    9 v42492/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove549 v42640/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove583;v28569/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove227 v31468/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove251 v37296/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove271 v39005/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove288 v33369/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove310 v33657/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove328 v41262/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove347 v41353/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove381 v40977/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove420 v451\
    59/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    450 v42082/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove473 v45676/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove492 v45121/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove510 v45240/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove530 v45798/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove551 v45874/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove584;v28579/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove227 v31456/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v37304/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove271 v39015/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove288 v33351/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove311 v3\
    3615/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve328 v41217/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove347 v41308/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove381 v40982/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove420 v45143/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove449 v42088/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove473 v45671/EN.Certificate.ReplayGluingRows.Block074.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove492 v45118/EN.Certificate.ReplayGluingRows.B\
    lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove511 v45210/EN.Certificate.ReplayGlui\
    ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove530 v45797/EN.Certificate.Re\
    playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove551 v45849/EN.Certif\
    icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove584"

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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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

end EN.Certificate.ReplayGluingRows.Block074.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block074.Rows016From000

open EN.Certificate.ReplayGluingRows.Block074
    EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 016 starting at column 000. -/
noncomputable def Row016From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;v01378 v02159;v05047 v05392 v07473 v07563;v01317 v02078;v05004 v05252 v07436 v\
    07526;v01396 v02194;v05034 v05329 v07467 v07557;v05053 v05357 v07467 v07557;v05451 v06302 v082\
    77 v08766;v05423 v06267 v08242 v08724;v05456 v06316 v08294 v08801;v05462 v06323 v08287 v08794;\
    v05619 v06554 v08422 v09006;v05514 v06428 v08361 v08932;v05591 v06519 v08402 v08980;v05626 v06\
    568 v08435 v09025;v05633 v06575 v08428 v09018;v06300 v08764 v09127 v12065;v06223 v08673 v0910\
    1 v12033"

/-- The serialization and relabeling witnesses for row 016 from column 000. -/
noncomputable def Row016From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;v01378/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove0 v02159/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove28;v05047/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove79 v05392/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove114 v07473/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove138 v07563/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove167;v01317/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove1 v02078/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove29;v05004/EN.Certificate\
    .ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove79 v05252/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove114 v07436\
    /EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove13\
    8 v07526/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove167;v01396/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove1 v02194/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove29;v05034/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove80 v05329/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove114 v07467/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove138 v07557/EN.Certificate.ReplayGluingRows.Block074.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove167;v05053/EN.Certificate.ReplayGluingRows.B\
    lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove79 v05357/EN.Certificate.ReplayGluin\
    gRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove114 v07467/EN.Certificate.Rep\
    layGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove140 v07557/EN.Certifi\
    cate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove169;v05451/EN\
    .Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove81 v0\
    6302/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve115 v08277/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove141 v08766/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove170;v05423/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove81 v06267/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove115 v08242/EN.Certificate.ReplayGluingRows.Block074.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0001.maskMove141 v08724/EN.Certificate.ReplayGluingRows.Block074.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove170;v05456/EN.Certificate.ReplayGluingRows.Bl\
    ock074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove81 v06316/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove115 v08294/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove141 v08801/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove170;v05462/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove82 v06\
    323/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
    e115 v08287/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001\
    .maskMove141 v08794/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove170;v05619/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove83 v06554/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove116 v08422/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove144 v09006/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove172;v05514/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove83 v06428/EN.Certificate.ReplayGluingR\
    ows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v08361/EN.Certificate.Repla\
    yGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove144 v08932/EN.Certifica\
    te.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove172;v05591/EN.C\
    ertificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove83 v065\
    19/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    116 v08402/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove144 v08980/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove172;v05626/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove83 v06568/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove116 v08435/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0001.maskMove144 v09025/EN.Certificate.ReplayGluingRows.Block074.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove172;v05633/EN.Certificate.ReplayGluingRows.Bloc\
    k074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove83 v06575/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v08428/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove144 v09018/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove172;v06300/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v0876\
    4/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove1\
    19 v09127/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove146 v12065/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0001.maskMove176;v06223/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove84 v08673/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove119 v09101/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove146 v12033/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove176"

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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
    ";;;;;;;;;;;;;;;;;v16874 v16895 v17079 v17110 v17079 v17110 v17526 v17541 v24645 v24672 v24798 \
    v24853 v24798 v24853 v25330 v25359;v05022 v05378 v07437 v07527;v16865 v16886 v17075 v17106 v17\
    061 v17092 v17520 v17535 v24633 v24660 v24789 v24844 v24763 v24818 v25316 v25345;v05058 v0539\
    9 v07468 v07558;v16870 v16891 v17078 v17109 v17068 v17099 v17525 v17540 v24643 v24670 v24796 v\
    24851 v24784 v24839 v25328 v25357;v16873 v16894 v17078 v17109 v17072 v17103 v17525 v17540 v246\
    39 v24666 v24793 v24848 v24778 v24833 v25324 v25353;v17985 v18049 v18113 v18194 v18973 v19448 \
    v20063 v20102 v24645 v24798 v24672 v24853 v26078 v26616 v28187 v28253;v17980 v18046 v18110 v18\
    191 v18969 v19443 v20062 v20101 v24633 v24789 v24660 v24844 v26071 v26608 v28185 v28251;v1798\
    7 v18051 v18115 v18196 v18974 v19450 v20060 v20099 v24646 v24799 v24673 v24854 v26080 v26620 v\
    28182 v28248;v17988 v18050 v18114 v18195 v18975 v19451 v20056 v20095 v24639 v24793 v24666 v248\
    48 v26081 v26619 v28173 v28239;v18040 v18425 v18506 v18606 v19004 v19487 v20384 v20413 v25655 \
    v25810 v25810 v26476 v26133 v26682 v28954 v29000;v18029 v18413 v18499 v18599 v18989 v19469 v20\
    369 v20398 v25649 v25795 v25803 v26468 v26109 v26655 v28928 v28974;v18035 v18420 v18503 v1860\
    3 v19000 v19482 v20383 v20412 v25649 v25803 v25795 v26468 v26126 v26674 v28952 v28998;v18043 v\
    18427 v18508 v18608 v19005 v19489 v20381 v20410 v25658 v25815 v25816 v26480 v26135 v26686 v289\
    49 v28995;v18044 v18428 v18507 v18607 v19006 v19490 v20375 v20404 v25657 v25814 v25814 v26479 \
    v26136 v26685 v28937 v28983;v21813 v21893 v21951 v22021 v24798 v24853 v25330 v25359 v26078 v28\
    187 v26616 v28253 v30498 v34904 v35162 v35193;v21807 v21889 v21948 v22018 v24763 v24818 v2531\
    6 v25345 v26071 v28185 v26608 v28251 v30487 v34883 v35151 v35182"

/-- Consecutive entries of Row017From000Witnesses, part 0. -/
noncomputable def Row017From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;;;;v16874/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Ma\
    skMo\
    ves.Part0001.maskMove228 v16895/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove252 v17079/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0002.maskMove272 v17110/EN.Certificate.ReplayGluingRows.Block074.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0002.maskMove289 v17079/EN.Certificate.ReplayGluingRows.Block0\
    74.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove312 v17110/EN.Certificate.ReplayGluingRow\
    s.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove329 v17526/EN.Certificate.ReplayG\
    luingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove348 v17541/EN.Certificate\
    .ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v24645/EN.Cer\
    tificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove421 v2467\
    2/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove4\
    51 v24798/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.m\
    askMove474 v24853/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0003.maskMove493 v24798/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0004.maskMove514 v24853/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0004.maskMove531 v25330/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0004.maskMove553 v25359/EN.Certificate.ReplayGluingRows.Block074.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0004.maskMove585;v05022/EN.Certificate.ReplayGluingRows.Bloc\
    k074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove54 v05378/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove72 v07437/EN.Certificate.ReplayG\
    luingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove118 v07527/EN.Certificate\
    .ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove174;v16865/EN.Cer\
    tificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v1688\
    6/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove2\
    53 v17075/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.m\
    askMove272 v17106/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0002.maskMove289 v17061/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0002.maskMove312 v17092/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0002.maskMove329 v17520/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0002.maskMove350 v17535/EN.Certificate.ReplayGluingRows.Block074.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0003.maskMove384 v24633/EN.Certificate.ReplayGluingRows.Bloc\
    k074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove422 v24660/EN.Certificate.ReplayGluingR\
    ows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove452 v24789/EN.Certificate.Repla\
    yGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove474 v24844/EN.Certifica\
    te.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove493 v24763/EN.C\
    ertificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove514 v24\
    818/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMov\
    e531 v25316/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004\
    .maskMove555 v25345/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0004.maskMove587;v05058/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove54 v05399/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove72 v07468/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove118 v07558/EN.Certificate.ReplayGluingRows.Block074.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove174;v16870/EN.Certificate.ReplayGluingRows.Bloc\
    k074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v16891/EN.Certificate.ReplayGluingR\
    ows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v17078/EN.Certificate.Repla\
    yGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v17109/EN.Certifica\
    te.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove289 v17068/EN.C\
    ertificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove312 v17\
    099/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMov\
    e329 v17525/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002\
    .maskMove350 v17540/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0003.maskMove384 v24643/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0003.maskMove422 v24670/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0003.maskMove452 v24796/EN.Certificate.ReplayGluingRows.Block074.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0003.maskMove474 v24851/EN.Certificate.ReplayGluingRows.Block074.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove493 v24784/EN.Certificate.ReplayGluingRows.Bl\
    ock074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove514 v24839/EN.Certificate.ReplayGluin\
    gRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove531 v25328/EN.Certificate.Rep\
    layGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove555 v25357/EN.Certifi\
    cate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove587;v16873/EN\
    .Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v\
    16894/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
    ove253 v17078/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    02.maskMove273 v17109/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0002.maskMove290 v17072/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0002.maskMove312 v17103/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0002.maskMove329 v17525/EN.Certificate.ReplayGluingRows.Block074.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0002.maskMove352 v17540/EN.Certificate.ReplayGluingRows.Block074\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove386 v24639/EN.Certificate.ReplayGluingRows.\
    Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove422 v24666/EN.Certificate.ReplayGlu\
    ingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove452 v24793/EN.Certificate.R\
    eplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove474 v24848/EN.Certi\
    ficate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove493 v24778/\
    EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove51\
    4 v24833/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove531 v25324/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove556 v25353/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove588;v17985/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove230 v18049/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove254 v18113/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v18194/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v18973/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v19448/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove331 v20063/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove354 v20102/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove388 v246\
    45/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    424 v24798/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove453 v24672/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove476 v24853/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove494 v26078/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove515 v26616/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove532 v28187/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove557 v28253/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove589;v17980/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove230 v18046/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v18110/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v18191/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v1\
    8969/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve314 v19443/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove331 v20062/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove354 v20101/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove388 v24633/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove423 v24789/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v24660/EN.Certificate.ReplayGluingRows.Block074.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove475 v24844/EN.Certificate.ReplayGluingRows.B\
    lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove494 v26071/EN.Certificate.ReplayGlui\
    ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove515 v26608/EN.Certificate.Re\
    playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove532 v28185/EN.Certif\
    icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove557 v28251/E\
    N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove589;\
    v17987/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move230 v18051/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove254 v18115/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove274 v18196/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove291 v18974/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove314 v19450/EN.Certificate.ReplayGluingRows.Block074.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove331 v20060/EN.Certificate.ReplayGluingRows.Block07\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove354 v20099/EN.Certificate.ReplayGluingRows\
    .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove388 v24646/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove424 v24799/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v24673/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove476 v24854\
    /EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove49\
    4 v26080/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove515 v26620/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove532 v28182/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove557 v28248/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove589;v17988/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove230 v18050/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v18114/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v18195/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v18975/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v19451/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove331 v20056/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove354 v200\
    95/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    388 v24639/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove423 v24793/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove453 v24666/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove475 v24848/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove494 v26081/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove515 v26619/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove532 v28173/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove557 v28239/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove589;v18040/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v18425/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove257 v18506/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove276 v1\
    8606/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve293 v19004/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove317 v19487/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove334 v20384/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove360 v20413/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove394 v25655/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove428 v25810/EN.Certificate.ReplayGluingRows.Block074.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove456 v25810/EN.Certificate.ReplayGluingRows.B\
    lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove478 v26476/EN.Certificate.ReplayGlui\
    ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove497 v26133/EN.Certificate.Re\
    playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove517 v26682/EN.Certif\
    icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove534 v28954/E\
    N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove562 \
    v29000/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move594;v18029/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove234 v18413/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove257 v18499/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove276 v18599/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove293 v18989/EN.Certificate.ReplayGluingRows.Block074.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove317 v19469/EN.Certificate.ReplayGluingRows.Block07\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove334 v20369/EN.Certificate.ReplayGluingRows\
    .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove361 v20398/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove395 v25649/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove428 v25795/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove456 v25803\
    /EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove47\
    8 v26468/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove497 v26109/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove517 v26655/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove534 v28928/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove563 v28974/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove595"

/-- Consecutive entries of Row017From000Witnesses, part 1. -/
noncomputable def Row017From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v18035/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v18420/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove257 v18503/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove276 v18603/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove293 v19000/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove317 v19482/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove334 v203\
    83/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    360 v20412/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove394 v25649/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove427 v25803/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove456 v25795/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove478 v26468/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove496 v26126/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove517 v26674/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove534 v28952/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove562 v28998/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove594;v18043/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v18427/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove257 v1\
    8508/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve276 v18608/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove293 v19005/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove317 v19489/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove334 v20381/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove361 v20410/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove395 v25658/EN.Certificate.ReplayGluingRows.Block074.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove428 v25815/EN.Certificate.ReplayGluingRows.B\
    lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove456 v25816/EN.Certificate.ReplayGlui\
    ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove478 v26480/EN.Certificate.Re\
    playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove497 v26135/EN.Certif\
    icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove517 v26686/E\
    N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove534 \
    v28949/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move563 v28995/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove595;v18044/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove234 v18428/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove257 v18507/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove276 v18607/EN.Certificate.ReplayGluingRows.Block074.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove293 v19006/EN.Certificate.ReplayGluingRows.Block07\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove317 v19490/EN.Certificate.ReplayGluingRows\
    .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove334 v20375/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove361 v20404/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove395 v25657/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove428 v25814\
    /EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove45\
    6 v25814/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove478 v26479/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove497 v26136/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove517 v26685/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove534 v28937/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove563 v28983/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove595;v21813/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove238 v21893/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v21951/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove279 v22021/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove296 v24798/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove321 v248\
    53/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    338 v25330/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove370 v25359/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove404 v26078/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove433 v28187/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove460 v26616/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove481 v28253/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove500 v30498/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove521 v34904/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove537 v35162/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove570 v35193/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove602;v21807/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove238 v2\
    1889/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve262 v21948/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove279 v22018/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove296 v24763/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove321 v24818/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove338 v25316/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove371 v25345/EN.Certificate.ReplayGluingRows.Block074.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove405 v26071/EN.Certificate.ReplayGluingRows.B\
    lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove433 v28185/EN.Certificate.ReplayGlui\
    ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove460 v26608/EN.Certificate.Re\
    playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove481 v28251/EN.Certif\
    icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove500 v30487/E\
    N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove521 \
    v34883/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move537 v35151/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove571 v35182/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove603"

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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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

end EN.Certificate.ReplayGluingRows.Block074.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block074.Rows016From000

open EN.Certificate.ReplayGluingRows.Block074
    EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 018 starting at column 000. -/
noncomputable def Row018From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;v01299 v02059;v04997 v05245 v07424 v07514;v01359 v02141;v05028 v05322 v0743\
    1 v07521;v05033 v05350 v07431 v07521;v05424 v06225 v08244 v08675;v05418 v06218 v08237 v08668;v\
    05431 v06239 v08272 v08710;v05438 v06246 v08265 v08703;v05556 v06477 v08362 v08933;v05500 v064\
    14 v08348 v08919;v05549 v06470 v08355 v08926;v05563 v06491 v08390 v08968;v05570 v06498 v08383 \
    v08961;v06265 v08722 v09102 v12034;v06216 v08666 v09096 v12028"

/-- The serialization and relabeling witnesses for row 018 from column 000. -/
noncomputable def Row018From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;v01299/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove0 v02059/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove28;v04997/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0000.maskMove79 v05245/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0000.maskMove114 v07424/EN.Certificate.ReplayGluingRows.Block074.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove138 v07514/EN.Certificate.ReplayGluingRows.B\
    lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove167;v01359/EN.Certificate.ReplayGlui\
    ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove0 v02141/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove28;v05028/EN.Certifica\
    te.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove79 v05322/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove114 v074\
    31/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    137 v07521/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove166;v05033/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove79 v05350/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove114 v07431/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0001.maskMove139 v07521/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0001.maskMove168;v05424/EN.Certificate.ReplayGluingRows.Block074.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove82 v06225/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove115 v08244/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove142 v08675/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove170;v05418/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove81 v06218/EN.Cer\
    tificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove115 v0823\
    7/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove1\
    41 v08668/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove170;v05431/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove82 v06239/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove115 v08272/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove142 v08710/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove170;v05438/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove82 v06246/EN.Certificate.ReplayGluingRows.Block0\
    74.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove115 v08265/EN.Certificate.ReplayGluingRow\
    s.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove142 v08703/EN.Certificate.ReplayG\
    luingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove170;v05556/EN.Certificate\
    .ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove83 v06477/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v08362\
    /EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove14\
    3 v08933/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove171;v05500/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove83 v06414/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove116 v08348/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove144 v08919/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove172;v05549/EN.Certificate.ReplayGluingRows.Block074.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove83 v06470/EN.Certificate.ReplayGluingRows.Block07\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v08355/EN.Certificate.ReplayGluingRows\
    .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove143 v08926/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove171;v05563/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove83 v06491/EN.Certi\
    ficate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v08390/\
    EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove14\
    3 v08968/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove171;v05570/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove83 v06498/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove116 v08383/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove143 v08961/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove171;v06265/EN.Certificate.ReplayGluingRows.Block074.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v08722/EN.Certificate.ReplayGluingRows.Block07\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove119 v09102/EN.Certificate.ReplayGluingRows\
    .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove145 v12034/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove175;v06216/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v08666/EN.Certi\
    ficate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove119 v09096/\
    EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove14\
    6 v12028/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove176"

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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
    ";;;;;;;;;;;;;;;;;;;v16862 v16883 v17059 v17090 v17059 v17090 v17518 v17533 v24630 v24657 \
      v24760 v24815 v24760 v24815 v25313 v25342;v05010 v05259 v07430 v07520;v16863 v16884 v170\
      60 v17091 v17065 v17096 v17519 v17534 v24632 v24659 v24762 v24817 v24781 v24836 v25315 v\
      25344;v16864 v16885 v17060 v17091 v17070 v17101 v17519 v17534 v24631 v24658 v24761 v2481\
      6 v24775 v24830 v25314 v25343;v17977 v18024 v18088 v18161 v18964 v19437 v20039 v20078 v2\
      4633 v24763 v24660 v24818 v26063 v26599 v28143 v28209;v17976 v18023 v18087 v18160 v1896\
      3 v19436 v20038 v20077 v24630 v24760 v24657 v24815 v26062 v26598 v28142 v28208;v17978 v1\
      8026 v18090 v18163 v18965 v19439 v20037 v20076 v24634 v24764 v24661 v24819 v26065 v2660\
      3 v28141 v28207;v17978 v18025 v18089 v18162 v18966 v19440 v20036 v20075 v24631 v24761 v2\
      4658 v24816 v26066 v26602 v28139 v28205;v18022 v18409 v18473 v18564 v18995 v19476 v2036\
      9 v20398 v25643 v25786 v25786 v26461 v26118 v26665 v28928 v28974;v18020 v18407 v18471 v1\
      8562 v18987 v19467 v20365 v20394 v25642 v25784 v25785 v26460 v26107 v26653 v28923 v28969\
      \x3bv18021 v18408 v18472 v18563 v18994 v19475 v20368 v20397 v25642 v25785 v25784 v26460 \
      v26117 v26664 v28927 v28973;v18025 v18410 v18475 v18566 v18996 v19478 v20367 v20396 v256\
      46 v25791 v25792 v26465 v26120 v26669 v28926 v28972;v18026 v18410 v18474 v18565 v18997 v\
      19479 v20366 v20395 v25645 v25790 v25790 v26464 v26121 v26668 v28924 v28970;v21803 v2186\
      3 v21931 v21994 v24789 v24844 v25316 v25345 v26063 v28143 v26599 v28209 v30493 v34895 v3\
      5151 v35182;v21802 v21862 v21930 v21993 v24760 v24815 v25313 v25342 v26062 v28142 v2659\
      8 v28208 v30486 v34880 v35148 v35179"

/-- Consecutive entries of Row019From000Witnesses, part 0. -/
noncomputable def Row019From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;v16862/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.\
    Mask\
    Moves.Part0001.maskMove228 v16883/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0001.maskMove252 v17059/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0002.maskMove272 v17090/EN.Certificate.ReplayGluingRows.Block074.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0002.maskMove289 v17059/EN.Certificate.ReplayGluingRows.Bloc\
    k074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove312 v17090/EN.Certificate.ReplayGluingR\
    ows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove329 v17518/EN.Certificate.Repla\
    yGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove348 v17533/EN.Certifica\
    te.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v24630/EN.C\
    ertificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove421 v24\
    657/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMov\
    e451 v24760/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003\
    .maskMove474 v24815/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0003.maskMove493 v24760/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0004.maskMove514 v24815/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0004.maskMove531 v25313/EN.Certificate.ReplayGluingRows.Block074.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0004.maskMove553 v25342/EN.Certificate.ReplayGluingRows.Block074.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove585;v05010/EN.Certificate.ReplayGluingRows.Bl\
    ock074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove54 v05259/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove72 v07430/EN.Certificate.Repla\
    yGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove117 v07520/EN.Certifica\
    te.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove173;v16863/EN.C\
    ertificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove228 v16\
    884/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMov\
    e252 v17060/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002\
    .maskMove272 v17091/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0002.maskMove289 v17065/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0002.maskMove312 v17096/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0002.maskMove329 v17519/EN.Certificate.ReplayGluingRows.Block074.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0002.maskMove348 v17534/EN.Certificate.ReplayGluingRows.Block074.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v24632/EN.Certificate.ReplayGluingRows.Bl\
    ock074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove421 v24659/EN.Certificate.ReplayGluin\
    gRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove451 v24762/EN.Certificate.Rep\
    layGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove474 v24817/EN.Certifi\
    cate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove493 v24781/EN\
    .Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove514 v\
    24836/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskM\
    ove531 v25315/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    04.maskMove553 v25344/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0004.maskMove585;v16864/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0001.maskMove228 v16885/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove252 v17060/EN.Certificate.ReplayGluingRows.Block074.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0002.maskMove273 v17091/EN.Certificate.ReplayGluingRows.Block074\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove290 v17070/EN.Certificate.ReplayGluingRows.\
    Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove312 v17101/EN.Certificate.ReplayGlu\
    ingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove329 v17519/EN.Certificate.R\
    eplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove351 v17534/EN.Certi\
    ficate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove385 v24631/\
    EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove42\
    1 v24658/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove451 v24761/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove474 v24816/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove493 v24775/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove514 v24830/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove531 v25314/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove554 v25343/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove586;v17977/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove230 v18024/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v18088/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v18161/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v189\
    64/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    314 v19437/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove331 v20039/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove354 v20078/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove388 v24633/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove424 v24763/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove453 v24660/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove476 v24818/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove494 v26063/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove515 v26599/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove532 v28143/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove557 v28209/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove589;v1\
    7976/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve230 v18023/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove254 v18087/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove274 v18160/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove291 v18963/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove314 v19436/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove331 v20038/EN.Certificate.ReplayGluingRows.Block074.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove354 v20077/EN.Certificate.ReplayGluingRows.B\
    lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove388 v24630/EN.Certificate.ReplayGlui\
    ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove424 v24760/EN.Certificate.Re\
    playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v24657/EN.Certif\
    icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove476 v24815/E\
    N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove494 \
    v26062/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move515 v26598/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove532 v28142/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove557 v28208/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove589;v17978/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove230 v18026/EN.Certificate.ReplayGluingRows.Block074.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v18090/EN.Certificate.ReplayGluingRows.Block07\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v18163/EN.Certificate.ReplayGluingRows\
    .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v18965/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v19439/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove331 v20037/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove354 v20076\
    /EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove38\
    8 v24634/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove424 v24764/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove453 v24661/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove476 v24819/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove494 v26065/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove515 v26603/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove532 v28141/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove557 v28207/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove589;v17978/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove231 v18025/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v18089/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v181\
    62/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    291 v18966/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove314 v19440/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove331 v20036/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove354 v20075/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove388 v24631/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove424 v24761/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v24658/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove476 v24816/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove494 v26066/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove515 v26602/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove532 v28139/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove557 v2\
    8205/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve589;v18022/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove234 v18409/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove257 v18473/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove276 v18564/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove293 v18995/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove317 v19476/EN.Certificate.ReplayGluingRows.Block074.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove334 v20369/EN.Certificate.ReplayGluingRows.B\
    lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove360 v20398/EN.Certificate.ReplayGlui\
    ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove394 v25643/EN.Certificate.Re\
    playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove428 v25786/EN.Certif\
    icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove456 v25786/E\
    N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove478 \
    v26461/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move497 v26118/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove517 v26665/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove534 v28928/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove562 v28974/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove594;v18020/EN.Certificate.ReplayGluingRows.Block074.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v18407/EN.Certificate.ReplayGluingRows.Block07\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove257 v18471/EN.Certificate.ReplayGluingRows\
    .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove276 v18562/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove293 v18987/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove317 v19467/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove334 v20365\
    /EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove36\
    0 v20394/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove394 v25642/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove428 v25784/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove456 v25785/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove478 v26460/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove497 v26107/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove517 v26653/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove534 v28923/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove562 v28969/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove594;v18021/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v18408/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove257 v184\
    72/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    276 v18563/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove293 v18994/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove317 v19475/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove334 v20368/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove360 v20397/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove394 v25642/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove427 v25785/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove456 v25784/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove478 v26460/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove496 v26117/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove517 v26664/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove534 v2\
    8927/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve562 v28973/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove594"

/-- Consecutive entries of Row019From000Witnesses, part 1. -/
noncomputable def Row019From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v18025/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove234 v18410/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove257 v18475/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove276 v18566/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove293 v18996/EN.Certificate.ReplayGluingRows.Block074.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove317 v19478/EN.Certificate.ReplayGluingRows.B\
    lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove334 v20367/EN.Certificate.ReplayGlui\
    ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove360 v20396/EN.Certificate.Re\
    playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove394 v25646/EN.Certif\
    icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove428 v25791/E\
    N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove456 \
    v25792/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move478 v26465/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove497 v26120/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove517 v26669/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove534 v28926/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove562 v28972/EN.Certificate.ReplayGluingRows.Block074.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove594;v18026/EN.Certificate.ReplayGluingRows.Block07\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v18410/EN.Certificate.ReplayGluingRows\
    .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove258 v18474/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove276 v18565/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove293 v18997/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove317 v19479\
    /EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove33\
    4 v20366/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove360 v20395/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove394 v25645/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove428 v25790/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove456 v25790/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove478 v26464/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove497 v26121/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove517 v26668/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove534 v28924/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove562 v28970/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove594;v21803/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove238 v218\
    63/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    262 v21931/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove279 v21994/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove296 v24789/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove321 v24844/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove338 v25316/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove370 v25345/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove404 v26063/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove433 v28143/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove460 v26599/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove481 v28209/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove500 v30493/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove521 v3\
    4895/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve537 v35151/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove570 v35182/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove602;v21802/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove238 v21862/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove262 v21930/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove279 v21993/EN.Certificate.ReplayGluingRows.Block074.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove296 v24760/EN.Certificate.ReplayGluingRows.B\
    lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove321 v24815/EN.Certificate.ReplayGlui\
    ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove338 v25313/EN.Certificate.Re\
    playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove370 v25342/EN.Certif\
    icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove404 v26062/E\
    N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove433 \
    v28142/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move460 v26598/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove481 v28208/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove500 v30486/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove521 v34880/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove537 v35148/EN.Certificate.ReplayGluingRows.Block074.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove570 v35179/EN.Certificate.ReplayGluingRows.Block07\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove602"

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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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

end EN.Certificate.ReplayGluingRows.Block074.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block074.Rows016From000

open EN.Certificate.ReplayGluingRows.Block074
    EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 020 starting at column 000. -/
noncomputable def Row020From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;v01436 v02270;v05041 v05336 v07456 v07546;v05059 v05364 v07461 v07551;v054\
    61 v06330 v08289 v08787;v05437 v06295 v08263 v08745;v05473 v06379 v08330 v08885;v05487 v06393 \
    v08323 v08878;v05640 v06582 v08436 v09026;v05535 v06456 v08389 v08967;v05612 v06547 v08416 v09\
    000;v05661 v06631 v08476 v09086;v05675 v06645 v08462 v09072;v06321 v08792 v09138 v12077;v0624\
    4 v08701 v09120 v12053"

/-- The serialization and relabeling witnesses for row 020 from column 000. -/
noncomputable def Row020From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;v01436/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b\
      7.MaskMoves.Part0000.maskMove0 v02270/EN.Certificate.ReplayGluingRows.Block074.SharedRow\
      sb657caa4c1b7.MaskMoves.Part0000.maskMove28;v05041/EN.Certificate.ReplayGluingRows.Block\
      074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove80 v05336/EN.Certificate.ReplayGlu\
      ingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove114 v07456/EN.Certifi\
      cate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove138 v07\
      546/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
      askMove167;v05059/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMo\
      ves.Part0000.maskMove80 v05364/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0000.maskMove114 v07461/EN.Certificate.ReplayGluingRows.Block074.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove140 v07551/EN.Certificate.ReplayGluingRo\
      ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove169;v05461/EN.Certificate.\
      ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove81 v06330/EN\
      .Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
      e115 v08289/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Pa\
      rt0001.maskMove142 v08787/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b\
      7.MaskMoves.Part0001.maskMove170;v05437/EN.Certificate.ReplayGluingRows.Block074.SharedR\
      owsb657caa4c1b7.MaskMoves.Part0000.maskMove81 v06295/EN.Certificate.ReplayGluingRows.Blo\
      ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove115 v08263/EN.Certificate.Replay\
      GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove141 v08745/EN.Cert\
      ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove170;\
      v05473/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      0.maskMove81 v06379/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mask\
      Moves.Part0000.maskMove115 v08330/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb65\
      7caa4c1b7.MaskMoves.Part0001.maskMove142 v08885/EN.Certificate.ReplayGluingRows.Block074\
      .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove170;v05487/EN.Certificate.ReplayGluin\
      gRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove81 v06393/EN.Certificat\
      e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove115 v08323\
      /EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
      Move141 v08878/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0001.maskMove170;v05640/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0000.maskMove83 v06582/EN.Certificate.ReplayGluingRows.Block074.Share\
      dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v08436/EN.Certificate.ReplayGluingRows.\
      Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove143 v09026/EN.Certificate.Rep\
      layGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove171;v05535/EN.C\
      ertificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove8\
      3 v06456/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      000.maskMove116 v08389/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
      askMoves.Part0001.maskMove144 v08967/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
      b657caa4c1b7.MaskMoves.Part0001.maskMove172;v05612/EN.Certificate.ReplayGluingRows.Block\
      074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove83 v06547/EN.Certificate.ReplayGlu\
      ingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v08416/EN.Certifi\
      cate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove143 v09\
      000/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
      askMove171;v05661/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMo\
      ves.Part0000.maskMove83 v06631/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0000.maskMove116 v08476/EN.Certificate.ReplayGluingRows.Block074.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove144 v09086/EN.Certificate.ReplayGluingRo\
      ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove172;v05675/EN.Certificate.\
      ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove83 v06645/EN\
      .Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
      e116 v08462/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Pa\
      rt0001.maskMove144 v09072/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b\
      7.MaskMoves.Part0001.maskMove172;v06321/EN.Certificate.ReplayGluingRows.Block074.SharedR\
      owsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v08792/EN.Certificate.ReplayGluingRows.Blo\
      ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove119 v09138/EN.Certificate.Replay\
      GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove145 v12077/EN.Cert\
      ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove175;\
      v06244/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      0.maskMove84 v08701/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mask\
      Moves.Part0000.maskMove119 v09120/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb65\
      7caa4c1b7.MaskMoves.Part0001.maskMove146 v12053/EN.Certificate.ReplayGluingRows.Block074\
      .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove176"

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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
    ";;;;;;;;;;;;;;;;;;;;;v16868 v16889 v17066 v17097 v17066 v17097 v17523 v17538 v24642 v24669 v24\
    783 v24838 v24783 v24838 v25327 v25356;v16869 v16890 v17067 v17098 v17071 v17102 v17524 v1753\
    9 v24638 v24665 v24782 v24837 v24777 v24832 v25323 v25352;v17982 v18037 v18101 v18182 v18976 v\
    19452 v20052 v20091 v24639 v24778 v24666 v24833 v26084 v26622 v28167 v28233;v17981 v18036 v181\
    00 v18181 v18972 v19447 v20051 v20090 v24631 v24775 v24658 v24830 v26077 v26614 v28166 v28232;\
    v17984 v18039 v18103 v18184 v18980 v19460 v20049 v20088 v24640 v24779 v24667 v24834 v26095 v26\
    644 v28165 v28231;v17983 v18038 v18102 v18183 v18983 v19463 v20048 v20087 v24637 v24776 v2466\
    4 v24831 v26099 v26640 v28163 v28229;v18041 v18422 v18488 v18588 v19007 v19491 v20381 v20410 v\
    25656 v25813 v25812 v26478 v26139 v26688 v28949 v28995;v18030 v18415 v18486 v18586 v18992 v194\
    73 v20367 v20396 v25651 v25798 v25805 v26472 v26115 v26661 v28926 v28972;v18036 v18421 v18487 \
    v18587 v19003 v19486 v20380 v20409 v25650 v25806 v25797 v26471 v26132 v26680 v28948 v28994;v18\
    047 v18424 v18490 v18590 v19011 v19499 v20378 v20407 v25663 v25830 v25827 v26492 v26150 v2671\
    0 v28947 v28993;v18048 v18423 v18489 v18589 v19014 v19502 v20373 v20402 v25661 v25829 v25825 v\
    26490 v26154 v26706 v28935 v28981;v21809 v21878 v21938 v22008 v24793 v24848 v25324 v25353 v260\
    82 v28160 v26621 v28226 v30501 v34900 v35158 v35189;v21808 v21877 v21937 v22007 v24761 v24816 \
    v25314 v25343 v26075 v28159 v26613 v28225 v30490 v34881 v35149 v35180"

/-- Consecutive entries of Row021From000Witnesses, part 0. -/
noncomputable def Row021From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;v16868/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b\
    7.Ma\
    skMoves.Part0001.maskMove228 v16889/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove252 v17066/EN.Certificate.ReplayGluingRows.Block074.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0002.maskMove272 v17097/EN.Certificate.ReplayGluingRows.Block074.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove289 v17066/EN.Certificate.ReplayGluingRows.Bl\
    ock074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove312 v17097/EN.Certificate.ReplayGluin\
    gRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove329 v17523/EN.Certificate.Rep\
    layGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove348 v17538/EN.Certifi\
    cate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v24642/EN\
    .Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove421 v\
    24669/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskM\
    ove451 v24783/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    03.maskMove474 v24838/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0003.maskMove493 v24783/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0004.maskMove514 v24838/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0004.maskMove531 v25327/EN.Certificate.ReplayGluingRows.Block074.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0004.maskMove553 v25356/EN.Certificate.ReplayGluingRows.Block074\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove585;v16869/EN.Certificate.ReplayGluingRows.\
    Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove228 v16890/EN.Certificate.ReplayGlu\
    ingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v17067/EN.Certificate.R\
    eplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v17098/EN.Certi\
    ficate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove289 v17071/\
    EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove31\
    2 v17102/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove329 v17524/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove349 v17539/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove383 v24638/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove422 v24665/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove452 v24782/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove474 v24837/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove493 v24777/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove514 v24832/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove531 v25323/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove556 v25352/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove588;v179\
    82/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    231 v18037/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove254 v18101/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove274 v18182/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove291 v18976/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove314 v19452/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove331 v20052/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove354 v20091/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove388 v24639/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove424 v24778/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v24666/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove476 v24833/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove494 v2\
    6084/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve515 v26622/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove532 v28167/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove557 v28233/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove589;v17981/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove231 v18036/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v18100/EN.Certificate.ReplayGluingRows.Block074.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v18181/EN.Certificate.ReplayGluingRows.B\
    lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v18972/EN.Certificate.ReplayGlui\
    ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v19447/EN.Certificate.Re\
    playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove331 v20051/EN.Certif\
    icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove354 v20090/E\
    N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove388 \
    v24631/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move423 v24775/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove453 v24658/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove475 v24830/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove494 v26077/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove515 v26614/EN.Certificate.ReplayGluingRows.Block074.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove532 v28166/EN.Certificate.ReplayGluingRows.Block07\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove557 v28232/EN.Certificate.ReplayGluingRows\
    .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove589;v17984/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove231 v18039/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v18103/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v18184\
    /EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove29\
    1 v18980/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove314 v19460/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove331 v20049/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove354 v20088/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove388 v24640/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove424 v24779/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v24667/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove476 v24834/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove494 v26095/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove515 v26644/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove532 v28165/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove557 v282\
    31/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    589;v17983/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove231 v18038/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove254 v18102/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove274 v18183/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove291 v18983/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove314 v19463/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove331 v20048/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove354 v20087/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove388 v24637/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove424 v24776/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v24664/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove476 v2\
    4831/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve494 v26099/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove515 v26640/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove532 v28163/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove557 v28229/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove589;v18041/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v18422/EN.Certificate.ReplayGluingRows.Block074.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove258 v18488/EN.Certificate.ReplayGluingRows.B\
    lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove276 v18588/EN.Certificate.ReplayGlui\
    ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove293 v19007/EN.Certificate.Re\
    playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove317 v19491/EN.Certif\
    icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove334 v20381/E\
    N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove360 \
    v20410/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move394 v25656/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove427 v25813/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove456 v25812/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove478 v26478/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove496 v26139/EN.Certificate.ReplayGluingRows.Block074.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove517 v26688/EN.Certificate.ReplayGluingRows.Block07\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove534 v28949/EN.Certificate.ReplayGluingRows\
    .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove562 v28995/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove594;v18030/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v18415/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove257 v18486\
    /EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove27\
    6 v18586/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove293 v18992/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove317 v19473/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove334 v20367/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove361 v20396/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove395 v25651/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove428 v25798/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove456 v25805/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove478 v26472/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove497 v26115/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove517 v26661/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove534 v289\
    26/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    563 v28972/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove595;v18036/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove234 v18421/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove258 v18487/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove276 v18587/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove293 v19003/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove317 v19486/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove334 v20380/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove360 v20409/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove394 v25650/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove427 v25806/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove456 v2\
    5797/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve478 v26471/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove496 v26132/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove517 v26680/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove534 v28948/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove562 v28994/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove594;v18047/EN.Certificate.ReplayGluingRows.Block074.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v18424/EN.Certificate.ReplayGluingRows.B\
    lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove258 v18490/EN.Certificate.ReplayGlui\
    ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove276 v18590/EN.Certificate.Re\
    playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove293 v19011/EN.Certif\
    icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove317 v19499/E\
    N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove334 \
    v20378/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move360 v20407/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove394 v25663/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove427 v25830/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove456 v25827/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove478 v26492/EN.Certificate.ReplayGluingRows.Block074.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove496 v26150/EN.Certificate.ReplayGluingRows.Block07\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove517 v26710/EN.Certificate.ReplayGluingRows\
    .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove534 v28947/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove562 v28993/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove594"

/-- Consecutive entries of Row021From000Witnesses, part 1. -/
noncomputable def Row021From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v18048/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v18423\
    /EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove25\
    8 v18489/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove276 v18589/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove293 v19014/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove317 v19502/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove334 v20373/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove361 v20402/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove395 v25661/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove427 v25829/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove456 v25825/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove478 v26490/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove496 v26154/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove517 v267\
    06/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    534 v28935/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove563 v28981/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove595;v21809/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove239 v21878/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove262 v21938/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove279 v22008/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove296 v24793/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove321 v24848/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove338 v25324/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove370 v25353/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove404 v26082/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove433 v2\
    8160/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve460 v26621/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove481 v28226/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove500 v30501/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove521 v34900/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove537 v35158/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove570 v35189/EN.Certificate.ReplayGluingRows.Block074.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove602;v21808/EN.Certificate.ReplayGluingRows.B\
    lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove239 v21877/EN.Certificate.ReplayGlui\
    ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v21937/EN.Certificate.Re\
    playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove279 v22007/EN.Certif\
    icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove296 v24761/E\
    N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove321 \
    v24816/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move338 v25314/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove371 v25343/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove405 v26075/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove433 v28159/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove460 v26613/EN.Certificate.ReplayGluingRows.Block074.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove481 v28225/EN.Certificate.ReplayGluingRows.Block07\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove500 v30490/EN.Certificate.ReplayGluingRows\
    .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove521 v34881/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove537 v35149/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove571 v35180/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove603"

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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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

end EN.Certificate.ReplayGluingRows.Block074.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block074.Rows016From000

open EN.Certificate.ReplayGluingRows.Block074
    EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 022 starting at column 000. -/
noncomputable def Row022From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;v16872 v16893 v17071 v17102 v17071 v17102 v17524 v17539 v24637 v24664 v2\
    4776 v24831 v24776 v24831 v25322 v25351;v17986 v18042 v18106 v18187 v18976 v19452 v20052 v2009\
    1 v24643 v24784 v24670 v24839 v26082 v26621 v28160 v28226;v17982 v18041 v18105 v18186 v18972 v\
    19447 v20051 v20090 v24632 v24781 v24659 v24836 v26075 v26613 v28159 v28225;v17988 v18044 v181\
    08 v18189 v18981 v19461 v20050 v20089 v24644 v24785 v24671 v24840 v26093 v26643 v28158 v28224;\
    v17987 v18043 v18107 v18188 v18983 v19463 v20048 v20087 v24638 v24782 v24665 v24837 v26097 v26\
    639 v28156 v28222;v18042 v18426 v18494 v18594 v19007 v19491 v20381 v20410 v25656 v25812 v2581\
    3 v26478 v26137 v26687 v28944 v28990;v18031 v18416 v18492 v18592 v18992 v19473 v20367 v20396 v\
    25650 v25797 v25806 v26471 v26113 v26660 v28925 v28971;v18037 v18422 v18493 v18593 v19003 v194\
    86 v20380 v20409 v25651 v25805 v25798 v26472 v26130 v26679 v28943 v28989;v18050 v18428 v18496 \
    v18596 v19012 v19500 v20379 v20408 v25662 v25826 v25831 v26491 v26148 v26709 v28942 v28988;v18\
    051 v18427 v18495 v18595 v19014 v19502 v20373 v20402 v25661 v25825 v25829 v26490 v26152 v2670\
    5 v28934 v28980;v21814 v21884 v21944 v22014 v24796 v24851 v25328 v25357 v26084 v28167 v26622 v\
    28233 v30501 v34900 v35158 v35189;v21809 v21883 v21943 v22013 v24762 v24817 v25315 v25344 v260\
    77 v28166 v26614 v28232 v30490 v34881 v35149 v35180"

/-- Consecutive entries of Row022From000Witnesses, part 0. -/
noncomputable def Row022From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;v16872/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.M\
    askMoves.Part0001.maskMove228 v16893/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove252 v17071/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove273 v17102/EN.Certificate.ReplayGluingRows.Block074.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove290 v17071/EN.Certificate.ReplayGluingRows.B\
    lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove313 v17102/EN.Certificate.ReplayGlui\
    ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove330 v17524/EN.Certificate.Re\
    playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove353 v17539/EN.Certif\
    icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove387 v24637/E\
    N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove421 \
    v24664/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move451 v24776/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove474 v24831/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove493 v24776/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove514 v24831/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove531 v25322/EN.Certificate.ReplayGluingRows.Block074.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove553 v25351/EN.Certificate.ReplayGluingRows.Block07\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove585;v17986/EN.Certificate.ReplayGluingRows\
    .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove231 v18042/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v18106/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v18187/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v18976\
    /EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove31\
    5 v19452/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove332 v20052/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove355 v20091/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove389 v24643/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove424 v24784/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove453 v24670/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove476 v24839/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove494 v26082/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove515 v26621/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove532 v28160/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove557 v28226/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove589;v179\
    82/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    230 v18041/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove254 v18105/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove274 v18186/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove291 v18972/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove315 v19447/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove332 v20051/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove355 v20090/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v24632/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove423 v24781/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v24659/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove475 v24836/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove494 v2\
    6075/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve515 v26613/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove532 v28159/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove557 v28225/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove589;v17988/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove231 v18044/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v18108/EN.Certificate.ReplayGluingRows.Block074.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v18189/EN.Certificate.ReplayGluingRows.B\
    lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v18981/EN.Certificate.ReplayGlui\
    ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v19461/EN.Certificate.Re\
    playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove331 v20050/EN.Certif\
    icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove355 v20089/E\
    N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 \
    v24644/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move424 v24785/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove453 v24671/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove476 v24840/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove494 v26093/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove515 v26643/EN.Certificate.ReplayGluingRows.Block074.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove532 v28158/EN.Certificate.ReplayGluingRows.Block07\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove557 v28224/EN.Certificate.ReplayGluingRows\
    .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove589;v17987/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove231 v18043/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v18107/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v18188\
    /EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove29\
    1 v18983/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove315 v19463/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove332 v20048/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove355 v20087/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove389 v24638/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove423 v24782/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v24665/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove475 v24837/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove494 v26097/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove515 v26639/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove532 v28156/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove557 v282\
    22/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    589;v18042/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove234 v18426/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove258 v18494/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove276 v18594/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove293 v19007/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove318 v19491/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove335 v20381/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove362 v20410/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove396 v25656/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove428 v25812/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove456 v25813/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove478 v2\
    6478/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve497 v26137/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove517 v26687/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove534 v28944/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove562 v28990/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove594;v18031/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v18416/EN.Certificate.ReplayGluingRows.Block074.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove257 v18492/EN.Certificate.ReplayGluingRows.B\
    lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove276 v18592/EN.Certificate.ReplayGlui\
    ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove293 v18992/EN.Certificate.Re\
    playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 v19473/EN.Certif\
    icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove335 v20367/E\
    N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove363 \
    v20396/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move397 v25650/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove428 v25797/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove456 v25806/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove478 v26471/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove497 v26113/EN.Certificate.ReplayGluingRows.Block074.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove517 v26660/EN.Certificate.ReplayGluingRows.Block07\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove534 v28925/EN.Certificate.ReplayGluingRows\
    .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove563 v28971/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove595;v18037/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v18422/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove257 v18493\
    /EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove27\
    6 v18593/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove293 v19003/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove318 v19486/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove335 v20380/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove362 v20409/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove396 v25651/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove427 v25805/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove456 v25798/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove478 v26472/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove496 v26130/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove517 v26679/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove534 v289\
    43/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    562 v28989/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove594;v18050/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove234 v18428/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove258 v18496/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove276 v18596/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove293 v19012/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove317 v19500/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove334 v20379/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove362 v20408/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove396 v25662/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove428 v25826/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove456 v2\
    5831/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve478 v26491/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove497 v26148/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove517 v26709/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove534 v28942/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove562 v28988/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove594;v18051/EN.Certificate.ReplayGluingRows.Block074.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v18427/EN.Certificate.ReplayGluingRows.B\
    lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove258 v18495/EN.Certificate.ReplayGlui\
    ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove276 v18595/EN.Certificate.Re\
    playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove293 v19014/EN.Certif\
    icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 v19502/E\
    N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove335 \
    v20373/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move363 v20402/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove397 v25661/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove428 v25825/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove456 v25829/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove478 v26490/EN.Certificate.ReplayGluingRows.Block074.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove497 v26152/EN.Certificate.ReplayGluingRows.Block07\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove517 v26705/EN.Certificate.ReplayGluingRows\
    .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove534 v28934/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove563 v28980/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove595"

/-- Consecutive entries of Row022From000Witnesses, part 1. -/
noncomputable def Row022From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v21814/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove239 v21884\
    /EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove26\
    2 v21944/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove279 v22014/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove296 v24796/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove321 v24851/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove338 v25328/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove370 v25357/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove404 v26084/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove433 v28167/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove460 v26622/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove481 v28233/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove500 v30501/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove522 v349\
    00/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    538 v35158/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove572 v35189/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove604;v21809/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove238 v21883/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove262 v21943/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove279 v22013/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove296 v24762/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove321 v24817/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove338 v25315/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove371 v25344/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove405 v26077/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove433 v2\
    8166/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve460 v26614/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove481 v28232/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove500 v30490/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove522 v34881/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove538 v35149/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove573 v35180/EN.Certificate.ReplayGluingRows.Block074.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove605"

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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
    ";;;;;;;;;;;;;;;;;;;;;;;v18207 v18620 v19032 v19522 v19032 v19522 v20812 v20938 v25628 v25\
      847 v25999 v26737 v25999 v26737 v30309 v30756;v18202 v18614 v19019 v19507 v19026 v19515 \
      v20808 v20933 v25622 v25840 v25984 v26720 v25992 v26729 v30304 v30750;v18208 v18622 v190\
      37 v19528 v19034 v19525 v20814 v20941 v25629 v25850 v26005 v26743 v26003 v26741 v30311 v\
      30759;v18209 v18623 v19036 v19527 v19035 v19526 v20813 v20940 v25631 v25849 v26001 v2674\
      2 v26004 v26740 v30310 v30758;v18237 v18657 v19122 v19632 v19077 v19577 v20839 v20971 v2\
      5682 v25892 v26188 v26869 v26043 v26803 v30342 v30796;v18219 v18636 v19101 v19608 v1905\
      6 v19553 v20825 v20955 v25671 v25868 v26173 v26842 v26030 v26776 v30326 v30778;v18232 v1\
      8651 v19109 v19617 v19071 v19570 v20832 v20963 v25678 v25885 v26164 v26852 v26038 v2679\
      5 v30334 v30787;v18238 v18659 v19127 v19638 v19079 v19580 v20841 v20974 v25684 v25895 v2\
      6194 v26875 v26045 v26807 v30344 v30799;v18239 v18660 v19126 v19637 v19080 v19581 v2084\
      0 v20973 v25683 v25894 v26192 v26874 v26046 v26806 v30343 v30798;v22160 v22726 v22898 v2\
      3256 v25755 v26561 v30432 v30908 v26078 v30498 v26993 v30990 v28187 v34904 v36790 v37890\
      \x3bv22147 v22711 v22887 v23243 v25740 v26544 v30419 v30893 v26071 v30487 v26985 v30977 \
      v28185 v34883 v36781 v37875"

/-- The serialization and relabeling witnesses for row 023 from column 000. -/
noncomputable def Row023From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;v18207/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0001.maskMove232 v18620/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove255 v19032/EN.Certificate.ReplayGluingRows.Block074.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v19522/EN.Certificate.ReplayGluingRows.Block074\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove292 v19032/EN.Certificate.ReplayGluingRows.\
    Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove316 v19522/EN.Certificate.ReplayGlu\
    ingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove333 v20812/EN.Certificate.R\
    eplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove356 v20938/EN.Certi\
    ficate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove390 v25628/\
    EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove42\
    6 v25847/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove454 v25999/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove477 v26737/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove495 v25999/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove516 v26737/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove533 v30309/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove558 v30756/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove590;v18202/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove232 v18614/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v19019/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v19507/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove292 v190\
    26/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    316 v19515/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove333 v20808/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove357 v20933/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove391 v25622/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove425 v25840/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove454 v25984/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove477 v26720/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove495 v25992/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove516 v26729/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove533 v30304/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove559 v30750/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove591;v1\
    8208/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve233 v18622/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove256 v19037/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove275 v19528/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove292 v19034/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove316 v19525/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove333 v20814/EN.Certificate.ReplayGluingRows.Block074.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove358 v20941/EN.Certificate.ReplayGluingRows.B\
    lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove392 v25629/EN.Certificate.ReplayGlui\
    ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove426 v25850/EN.Certificate.Re\
    playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove455 v26005/EN.Certif\
    icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove477 v26743/E\
    N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove495 \
    v26003/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move516 v26741/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove533 v30311/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove560 v30759/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove592;v18209/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove233 v18623/EN.Certificate.ReplayGluingRows.Block074.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 v19036/EN.Certificate.ReplayGluingRows.Block07\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v19527/EN.Certificate.ReplayGluingRows\
    .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove292 v19035/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove316 v19526/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove333 v20813/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove359 v20940\
    /EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove39\
    3 v25631/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove425 v25849/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove455 v26001/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove477 v26742/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove495 v26004/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove516 v26740/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove533 v30310/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove561 v30758/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove593;v18237/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v18657/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove259 v19122/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove277 v196\
    32/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    294 v19077/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove319 v19577/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove336 v20839/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove364 v20971/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove398 v25682/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove430 v25892/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove457 v26188/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove479 v26869/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove498 v26043/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove518 v26803/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove535 v30342/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove564 v3\
    0796/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve596;v18219/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove235 v18636/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove259 v19101/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove277 v19608/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove294 v19056/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove319 v19553/EN.Certificate.ReplayGluingRows.Block074.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove336 v20825/EN.Certificate.ReplayGluingRows.B\
    lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove364 v20955/EN.Certificate.ReplayGlui\
    ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove398 v25671/EN.Certificate.Re\
    playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove430 v25868/EN.Certif\
    icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove457 v26173/E\
    N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove479 \
    v26842/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move498 v26030/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove519 v26776/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove535 v30326/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove564 v30778/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove596;v18232/EN.Certificate.ReplayGluingRows.Block074.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v18651/EN.Certificate.ReplayGluingRows.Block07\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove259 v19109/EN.Certificate.ReplayGluingRows\
    .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove277 v19617/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v19071/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove319 v19570/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove336 v20832\
    /EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove36\
    5 v20963/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove399 v25678/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove430 v25885/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove457 v26164/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove479 v26852/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove498 v26038/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove518 v26795/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove535 v30334/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove565 v30787/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove597;v18238/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v18659/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove259 v191\
    27/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    277 v19638/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove294 v19079/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove319 v19580/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove336 v20841/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove364 v20974/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove398 v25684/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove430 v25895/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove457 v26194/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove479 v26875/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove498 v26045/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove519 v26807/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove535 v3\
    0344/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve564 v30799/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove596;v18239/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove235 v18660/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove259 v19126/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove277 v19637/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v19080/EN.Certificate.ReplayGluingRows.Block074.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove319 v19581/EN.Certificate.ReplayGluingRows.B\
    lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove336 v20840/EN.Certificate.ReplayGlui\
    ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove365 v20973/EN.Certificate.Re\
    playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove399 v25683/EN.Certif\
    icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove430 v25894/E\
    N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove457 \
    v26192/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move479 v26874/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove498 v26046/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove519 v26806/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove535 v30343/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove565 v30798/EN.Certificate.ReplayGluingRows.Block074.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove597;v22160/EN.Certificate.ReplayGluingRows.Block07\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove240 v22726/EN.Certificate.ReplayGluingRows\
    .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove263 v22898/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v23256/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove297 v25755/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove322 v26561\
    /EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove33\
    9 v30432/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove372 v30908/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove406 v26078/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove434 v30498/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove461 v26993/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove483 v30990/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove501 v28187/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove523 v34904/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove539 v36790/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove574 v37890/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove606;v22147/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove240 v227\
    11/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    263 v22887/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove280 v23243/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove297 v25740/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove322 v26544/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove339 v30419/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove372 v30893/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove406 v26071/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove434 v30487/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove461 v26985/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove483 v30977/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove501 v28185/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove523 v3\
    4883/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve539 v36781/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove575 v37875/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove606"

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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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

end EN.Certificate.ReplayGluingRows.Block074.Rows016From000
end
