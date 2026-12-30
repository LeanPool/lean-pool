/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.RowLiteral
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block089.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Targets
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingTemplateBridge
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Replay.Keys.P071
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block091Matrix
public import LeanPool.ErdosNesetril.Replay.Batches.GluingBlock093.B0001

/-! Check gluing witnesses and assemble the verified table for block 093. -/

@[expose] public section

/- ENReplay.Batches.GluingBlock093.B0002 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block093.Rows024From000

open EN.Certificate.ReplayGluingRows.Block093
    EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 024 starting at column 000. -/
noncomputable def Row024From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;v24226 v26444 v26626 v28195 v26626 v28195 v35141 v35172 v27006 v3\
      6798 v31003 v37902 v31003 v37902 v38024 v43674;v24227 v26445 v26625 v28196 v26638 v2823\
      7 v35144 v35175 v27000 v36797 v30997 v37901 v31009 v37919 v38021 v43676;v24222 v26439 v2\
      6617 v28199 v26619 v28239 v35145 v35176 v26995 v36791 v30992 v37891 v30994 v37895 v3801\
      8 v43667;v24216 v26432 v26609 v28198 v26602 v28205 v35142 v35173 v26989 v36784 v30986 v3\
      7884 v30981 v37880 v38015 v43663;v24230 v26449 v26630 v28200 v26640 v28229 v35143 v3517\
      4 v27008 v36802 v31006 v37904 v31015 v37913 v38026 v43675;v12524 v12618 v12914 v13273;v2\
      2195 v22295 v25366 v25402 v22371 v22458 v25494 v25552 v28551 v28804 v35269 v35320 v2861\
      7 v28882 v35371 v35432;v12541 v12643 v12997 v13356;v22217 v22317 v25371 v25407 v22390 v2\
      2477 v25520 v25578 v28586 v28839 v35287 v35338 v28652 v28917 v35389 v35450;v12542 v1263\
      6 v12953 v13312"

/-- The serialization and relabeling witnesses for row 024 from column 000. -/
noncomputable def Row024From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;v24226/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove233 v26444/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove253 v26626/EN.Certificate.ReplayGluingRows.Block093.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v28195/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove296 v26626/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove315 v28195/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove336 v35141/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove370 v35172/EN.Cert\
    ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove407 v27006\
    /EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove44\
    3 v36798/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove465 v31003/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove484 v37902/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove503 v31003/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove527 v37902/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove552 v38024/EN.Certificate.ReplayGluingRows.Block093.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove582 v43674/EN.Certificate.ReplayGluingRows.Block\
    093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove615;v24227/EN.Certificate.ReplayGluingRo\
    ws.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove233 v26445/EN.Certificate.Replay\
    GluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v26625/EN.Certificat\
    e.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v28196/EN.Ce\
    rtificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove296 v266\
    38/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    315 v28237/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove336 v35144/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove371 v35175/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove408 v27000/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove442 v36797/EN.Certificate.ReplayGluingRows.Block093.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove465 v30997/EN.Certificate.ReplayGluingRows.Block093.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove484 v37901/EN.Certificate.ReplayGluingRows.Blo\
    ck093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove503 v31009/EN.Certificate.ReplayGluing\
    Rows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove527 v37919/EN.Certificate.Repl\
    ayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove552 v38021/EN.Certific\
    ate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove583 v43676/EN.\
    Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove616;v2\
    4222/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve233 v26439/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove253 v26617/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove275 v28199/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove296 v26619/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove315 v28239/EN.Certificate.ReplayGluingRows.Block093.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove336 v35145/EN.Certificate.ReplayGluingRows.Block093.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove370 v35176/EN.Certificate.ReplayGluingRows.B\
    lock093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove407 v26995/EN.Certificate.ReplayGlui\
    ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove442 v36791/EN.Certificate.Re\
    playGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove465 v30992/EN.Certif\
    icate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove484 v37891/E\
    N.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove503 \
    v30994/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move527 v37895/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove552 v38018/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove582 v43667/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove615;v24216/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove234 v26432/EN.Certificate.ReplayGluingRows.Block093.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v26609/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v28198/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove296 v26602/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove315 v28205/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove336 v35142/EN.Cert\
    ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove370 v35173\
    /EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove40\
    7 v26989/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove443 v36784/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove466 v30986/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove484 v37884/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove503 v30981/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove527 v37880/EN.Certificate.ReplayGluingRows.Block093.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove552 v38015/EN.Certificate.ReplayGluingRows.Block\
    093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove584 v43663/EN.Certificate.ReplayGluingRo\
    ws.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove617;v24230/EN.Certificate.Replay\
    GluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove233 v26449/EN.Certificat\
    e.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v26630/EN.Ce\
    rtificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v282\
    00/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    296 v26640/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove315 v28229/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove336 v35143/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove371 v35174/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove408 v27008/EN.Certificate.ReplayGluingRows.Block093.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove442 v36802/EN.Certificate.ReplayGluingRows.Block093.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove465 v31006/EN.Certificate.ReplayGluingRows.Blo\
    ck093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove484 v37904/EN.Certificate.ReplayGluing\
    Rows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove503 v31015/EN.Certificate.Repl\
    ayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove527 v37913/EN.Certific\
    ate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove552 v38026/EN.\
    Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove583 v4\
    3675/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve616;v12524/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove46 v12618/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove60 v12914/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove131 v13273/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove211;v22195/EN.Certificate.ReplayGluingRows.Block093.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove237 v22295/EN.Certificate.ReplayGluingRows.Block093.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove257 v25366/EN.Certificate.ReplayGluingRows.Blo\
    ck093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 v25402/EN.Certificate.ReplayGluing\
    Rows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove299 v22371/EN.Certificate.Repl\
    ayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove320 v22458/EN.Certific\
    ate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove341 v25494/EN.\
    Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove378 v2\
    5552/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve415 v28551/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove446 v28804/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove469 v35269/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove489 v35320/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove508 v28617/EN.Certificate.ReplayGluingRows.Block093.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove532 v28882/EN.Certificate.ReplayGluingRows.Block093.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove557 v35371/EN.Certificate.ReplayGluingRows.B\
    lock093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove590 v35432/EN.Certificate.ReplayGlui\
    ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove623;v12541/EN.Certificate.Re\
    playGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove46 v12643/EN.Certifi\
    cate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove60 v12997/EN.\
    Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove131 v1\
    3356/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve211;v22217/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove237 v22317/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove257 v25371/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove278 v25407/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove299 v22390/EN.Certificate.ReplayGluingRows.Block093.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove320 v22477/EN.Certificate.ReplayGluingRows.Block093.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove341 v25520/EN.Certificate.ReplayGluingRows.B\
    lock093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove378 v25578/EN.Certificate.ReplayGlui\
    ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove415 v28586/EN.Certificate.Re\
    playGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove446 v28839/EN.Certif\
    icate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove469 v35287/E\
    N.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove489 \
    v35338/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move508 v28652/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove532 v28917/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove557 v35389/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove590 v35450/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove623;v12542/EN.Certificate.ReplayGluingRows.Block093.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove47 v12636/EN.Certificate.ReplayGluingRows.Block093\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove60 v12953/EN.Certificate.ReplayGluingRows.B\
    lock093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove131 v13312/EN.Certificate.ReplayGlui\
    ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove211"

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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template50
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template50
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template50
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template50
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template50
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template51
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template52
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template51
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template52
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template51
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
    ";;;;;;;;;;;;;;;;;;;;;;;;;v24232 v26451 v26633 v28242 v26633 v28242 v35160 v35191 v26999 v3680\
    5 v30998 v37917 v30998 v37917 v38020 v43679;v24223 v26440 v26620 v28248 v26618 v28244 v35161 v\
    35192 v26994 v36792 v30993 v37896 v30991 v37894 v38017 v43668;v24217 v26433 v26612 v28247 v266\
    01 v28206 v35150 v35181 v26986 v36783 v30987 v37889 v30978 v37879 v38013 v43664;v24233 v26453 \
    v26645 v28249 v26635 v28230 v35157 v35188 v27004 v36807 v31011 v37921 v31000 v37912 v38022 v43\
    677;v12552 v12709 v12928 v13287;v22197 v22297 v25379 v25415 v22373 v22460 v25498 v25556 v2854\
    7 v28800 v35271 v35322 v28613 v28878 v35373 v35434;v12580 v12745 v13003 v13362;v22219 v22319 v\
    25391 v25427 v22391 v22478 v25526 v25584 v28576 v28829 v35290 v35341 v28642 v28907 v35392 v354\
    53;v12584 v12734 v12959 v13318"

/-- The serialization and relabeling witnesses for row 025 from column 000. -/
noncomputable def Row025From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;v24232/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove233 v26451/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove253 v26633/EN.Certificate.ReplayGluingRows.Block093.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v28242/EN.Certificate.ReplayGluingRows.Block0\
    93.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove296 v26633/EN.Certificate.ReplayGluingRow\
    s.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove315 v28242/EN.Certificate.ReplayG\
    luingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove336 v35160/EN.Certificate\
    .ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove370 v35191/EN.Cer\
    tificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove407 v2699\
    9/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove4\
    43 v36805/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.m\
    askMove465 v30998/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0003.maskMove484 v37917/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0003.maskMove503 v30998/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0004.maskMove527 v37917/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0004.maskMove552 v38020/EN.Certificate.ReplayGluingRows.Block093.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0004.maskMove582 v43679/EN.Certificate.ReplayGluingRows.Bloc\
    k093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove615;v24223/EN.Certificate.ReplayGluingR\
    ows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v26440/EN.Certificate.Repla\
    yGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v26620/EN.Certifica\
    te.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v28248/EN.C\
    ertificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove296 v26\
    618/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMov\
    e315 v28244/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002\
    .maskMove336 v35161/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0002.maskMove370 v35192/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0003.maskMove407 v26994/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0003.maskMove443 v36792/EN.Certificate.ReplayGluingRows.Block093.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0003.maskMove466 v30993/EN.Certificate.ReplayGluingRows.Block093.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove484 v37896/EN.Certificate.ReplayGluingRows.Bl\
    ock093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove503 v30991/EN.Certificate.ReplayGluin\
    gRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove527 v37894/EN.Certificate.Rep\
    layGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove552 v38017/EN.Certifi\
    cate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove582 v43668/EN\
    .Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove615;v\
    24217/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
    ove234 v26433/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove254 v26612/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0002.maskMove275 v28247/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0002.maskMove296 v26601/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0002.maskMove315 v28206/EN.Certificate.ReplayGluingRows.Block093.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0002.maskMove336 v35150/EN.Certificate.ReplayGluingRows.Block093\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove372 v35181/EN.Certificate.ReplayGluingRows.\
    Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove409 v26986/EN.Certificate.ReplayGlu\
    ingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove443 v36783/EN.Certificate.R\
    eplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove466 v30987/EN.Certi\
    ficate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove484 v37889/\
    EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove50\
    3 v30978/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove527 v37879/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove552 v38013/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove584 v43664/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove617;v24233/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove234 v26453/EN.Certificate.ReplayGluingRows.Block093.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v26645/EN.Certificate.ReplayGluingRows.Block\
    093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v28249/EN.Certificate.ReplayGluingRo\
    ws.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove296 v26635/EN.Certificate.Replay\
    GluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove315 v28230/EN.Certificat\
    e.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove336 v35157/EN.Ce\
    rtificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove373 v351\
    88/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    410 v27004/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove443 v36807/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove466 v31011/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove484 v37921/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove504 v31000/EN.Certificate.ReplayGluingRows.Block093.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove527 v37912/EN.Certificate.ReplayGluingRows.Block093.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove552 v38022/EN.Certificate.ReplayGluingRows.Blo\
    ck093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove584 v43677/EN.Certificate.ReplayGluing\
    Rows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove619;v12552/EN.Certificate.Repl\
    ayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove46 v12709/EN.Certifica\
    te.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove61 v12928/EN.Ce\
    rtificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove131 v132\
    87/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    211;v22197/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove237 v22297/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove257 v25379/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove279 v25415/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove300 v22373/EN.Certificate.ReplayGluingRows.Block093.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove320 v22460/EN.Certificate.ReplayGluingRows.Block093.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove341 v25498/EN.Certificate.ReplayGluingRows.Blo\
    ck093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove378 v25556/EN.Certificate.ReplayGluing\
    Rows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove415 v28547/EN.Certificate.Repl\
    ayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove446 v28800/EN.Certific\
    ate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove469 v35271/EN.\
    Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove489 v3\
    5322/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve508 v28613/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove532 v28878/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove557 v35373/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove590 v35434/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove623;v12580/EN.Certificate.ReplayGluingRows.Block093.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0000.maskMove46 v12745/EN.Certificate.ReplayGluingRows.Block093.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove60 v13003/EN.Certificate.ReplayGluingRows.Blo\
    ck093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove131 v13362/EN.Certificate.ReplayGluing\
    Rows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove211;v22219/EN.Certificate.Repl\
    ayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove237 v22319/EN.Certific\
    ate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove257 v25391/EN.\
    Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 v2\
    5427/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve300 v22391/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove320 v22478/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove341 v25526/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove378 v25584/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove415 v28576/EN.Certificate.ReplayGluingRows.Block093.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove446 v28829/EN.Certificate.ReplayGluingRows.Block093.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove469 v35290/EN.Certificate.ReplayGluingRows.B\
    lock093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove489 v35341/EN.Certificate.ReplayGlui\
    ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove508 v28642/EN.Certificate.Re\
    playGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove532 v28907/EN.Certif\
    icate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove557 v35392/E\
    N.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove590 \
    v35453/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move623;v12584/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    000.maskMove46 v12734/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0000.maskMove61 v12959/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove131 v13318/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove211"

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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template50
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template50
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template50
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template50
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template51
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template52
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template51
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template52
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template51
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

end EN.Certificate.ReplayGluingRows.Block093.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block093.Rows024From000

open EN.Certificate.ReplayGluingRows.Block093
    EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 026 starting at column 000. -/
noncomputable def Row026From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v24221 v26438 v26616 v28253 v26616 v28253 v35162 v35193 v26993 v3679\
    0 v30990 v37890 v30990 v37890 v38016 v43665;v24214 v26430 v26608 v28251 v26599 v28209 v35151 v\
    35182 v26985 v36781 v30984 v37883 v30977 v37875 v38012 v43660;v24224 v26442 v26623 v28254 v266\
    22 v28233 v35158 v35189 v26997 v36794 v30994 v37895 v30995 v37893 v38018 v43667;v12565 v12695 \
    v12907 v13266;v22194 v22294 v25378 v25414 v22370 v22457 v25497 v25555 v28550 v28803 v35273 v35\
    324 v28616 v28881 v35375 v35436;v12571 v12741 v12990 v13349;v22216 v22316 v25390 v25426 v2238\
    9 v22476 v25525 v25583 v28585 v28838 v35291 v35342 v28651 v28916 v35393 v35454;v12577 v12723 v\
    12946 v13305"

/-- The serialization and relabeling witnesses for row 026 from column 000. -/
noncomputable def Row026From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v24221/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove233 v26438/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove253 v26616/EN.Certificate.ReplayGluingRows.Block093.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v28253/EN.Certificate.ReplayGluingRows.Block\
    093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove296 v26616/EN.Certificate.ReplayGluingRo\
    ws.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove315 v28253/EN.Certificate.Replay\
    GluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove336 v35162/EN.Certificat\
    e.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove370 v35193/EN.Ce\
    rtificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove407 v269\
    93/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    443 v36790/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove465 v30990/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove484 v37890/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove503 v30990/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove527 v37890/EN.Certificate.ReplayGluingRows.Block093.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove552 v38016/EN.Certificate.ReplayGluingRows.Block093.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove582 v43665/EN.Certificate.ReplayGluingRows.Blo\
    ck093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove615;v24214/EN.Certificate.ReplayGluing\
    Rows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v26430/EN.Certificate.Repl\
    ayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v26608/EN.Certific\
    ate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v28251/EN.\
    Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove296 v2\
    6599/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve315 v28209/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove336 v35151/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove372 v35182/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove409 v26985/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove443 v36781/EN.Certificate.ReplayGluingRows.Block093.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove466 v30984/EN.Certificate.ReplayGluingRows.Block093.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove484 v37883/EN.Certificate.ReplayGluingRows.B\
    lock093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove503 v30977/EN.Certificate.ReplayGlui\
    ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove527 v37875/EN.Certificate.Re\
    playGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove552 v38012/EN.Certif\
    icate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove584 v43660/E\
    N.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove617;\
    v24224/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move234 v26442/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove254 v26623/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove275 v28254/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove296 v26622/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove315 v28233/EN.Certificate.ReplayGluingRows.Block093.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove336 v35158/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove373 v35189/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove410 v26997/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove442 v36794/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove466 v30994/EN.Cert\
    ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove485 v37895\
    /EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove50\
    4 v30995/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove527 v37893/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove552 v38018/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove586 v43667/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove619;v12565/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove49 v12695/EN.Certificate.ReplayGluingRows.Block093.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove61 v12907/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove131 v13266/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove211;v22194/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove237 v22294/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove257 v25378/EN.Cert\
    ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove279 v25414\
    /EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove30\
    0 v22370/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove320 v22457/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove341 v25497/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove378 v25555/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove415 v28550/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove446 v28803/EN.Certificate.ReplayGluingRows.Block093.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove469 v35273/EN.Certificate.ReplayGluingRows.Block\
    093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove489 v35324/EN.Certificate.ReplayGluingRo\
    ws.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove508 v28616/EN.Certificate.Replay\
    GluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove532 v28881/EN.Certificat\
    e.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove557 v35375/EN.Ce\
    rtificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove590 v354\
    36/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    623;v12571/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove48 v12741/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove61 v12990/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove131 v13349/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove211;v22216/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove237 v22316/EN.Certificate.ReplayGluingRows.Block093.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove257 v25390/EN.Certificate.ReplayGluingRows.Block\
    093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove279 v25426/EN.Certificate.ReplayGluingRo\
    ws.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove300 v22389/EN.Certificate.Replay\
    GluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove320 v22476/EN.Certificat\
    e.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove341 v25525/EN.Ce\
    rtificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove378 v255\
    83/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    415 v28585/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove446 v28838/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove469 v35291/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove489 v35342/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove508 v28651/EN.Certificate.ReplayGluingRows.Block093.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove532 v28916/EN.Certificate.ReplayGluingRows.Block093.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove557 v35393/EN.Certificate.ReplayGluingRows.Blo\
    ck093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove590 v35454/EN.Certificate.ReplayGluing\
    Rows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove623;v12577/EN.Certificate.Repl\
    ayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove48 v12723/EN.Certifica\
    te.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove61 v12946/EN.Ce\
    rtificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove131 v133\
    05/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    211"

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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template50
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template50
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template50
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template51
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template52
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template51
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template52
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template51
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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v24213 v26429 v26598 v28208 v26598 v28208 v35148 v35179 v26984 v367\
    80 v30976 v37874 v30976 v37874 v38011 v43659;v24220 v26437 v26606 v28210 v26614 v28232 v35149 \
    v35180 v26991 v36788 v30981 v37880 v30989 v37886 v38015 v43663;v12558 v12688 v12900 v13259;v22\
    193 v22293 v25375 v25411 v22369 v22456 v25493 v25551 v28549 v28802 v35268 v35319 v28615 v2888\
    0 v35370 v35431;v12554 v12707 v12971 v13330;v22212 v22312 v25379 v25415 v22386 v22473 v25515 v\
    25573 v28583 v28836 v35282 v35333 v28649 v28914 v35384 v35445;v12564 v12700 v12940 v13299"

/-- The serialization and relabeling witnesses for row 027 from column 000. -/
noncomputable def Row027From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v24213/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0001.maskMove233 v26429/EN.Certificate.ReplayGluingRows.Block093.\
      SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v26598/EN.Certificate.ReplayGluing\
      Rows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v28208/EN.Certificat\
      e.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove296 v26598\
      /EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
      Move315 v28208/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0002.maskMove336 v35148/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0002.maskMove370 v35179/EN.Certificate.ReplayGluingRows.Block093.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove407 v26984/EN.Certificate.ReplayGluingRows\
      .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove443 v36780/EN.Certificate.Re\
      playGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove465 v30976/EN.\
      Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
      484 v37874/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0003.maskMove503 v30976/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0004.maskMove527 v37874/EN.Certificate.ReplayGluingRows.Block093.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0004.maskMove552 v38011/EN.Certificate.ReplayGluingRows.Blo\
      ck093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove582 v43659/EN.Certificate.Replay\
      GluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove615;v24220/EN.Cert\
      ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove233 \
      v26437/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      1.maskMove253 v26606/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mas\
      kMoves.Part0002.maskMove275 v28210/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0002.maskMove296 v26614/EN.Certificate.ReplayGluingRows.Block09\
      3.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove315 v28232/EN.Certificate.ReplayGlui\
      ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove336 v35149/EN.Certific\
      ate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove371 v351\
      80/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
      skMove408 v26991/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMov\
      es.Part0003.maskMove442 v36788/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0003.maskMove465 v30981/EN.Certificate.ReplayGluingRows.Block093.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove485 v37880/EN.Certificate.ReplayGluingRo\
      ws.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove504 v30989/EN.Certificate.\
      ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove527 v37886/E\
      N.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
      ve552 v38015/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.P\
      art0004.maskMove585 v43663/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1\
      b7.MaskMoves.Part0004.maskMove618;v12558/EN.Certificate.ReplayGluingRows.Block093.Shared\
      Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove46 v12688/EN.Certificate.ReplayGluingRows.Bl\
      ock093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove60 v12900/EN.Certificate.Replay\
      GluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove131 v13259/EN.Cert\
      ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove211;\
      v22193/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      1.maskMove237 v22293/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mas\
      kMoves.Part0002.maskMove257 v25375/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0002.maskMove278 v25411/EN.Certificate.ReplayGluingRows.Block09\
      3.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove300 v22369/EN.Certificate.ReplayGlui\
      ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove320 v22456/EN.Certific\
      ate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove341 v254\
      93/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
      skMove378 v25551/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMov\
      es.Part0003.maskMove415 v28549/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0003.maskMove446 v28802/EN.Certificate.ReplayGluingRows.Block093.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove469 v35268/EN.Certificate.ReplayGluingRo\
      ws.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove489 v35319/EN.Certificate.\
      ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove508 v28615/E\
      N.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
      ve532 v28880/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.P\
      art0004.maskMove557 v35370/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1\
      b7.MaskMoves.Part0004.maskMove590 v35431/EN.Certificate.ReplayGluingRows.Block093.Shared\
      Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove623;v12554/EN.Certificate.ReplayGluingRows.B\
      lock093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove48 v12707/EN.Certificate.Repla\
      yGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove60 v12971/EN.Cert\
      ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove131 \
      v13330/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      1.maskMove211;v22212/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mas\
      kMoves.Part0001.maskMove237 v22312/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0002.maskMove257 v25379/EN.Certificate.ReplayGluingRows.Block09\
      3.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 v25415/EN.Certificate.ReplayGlui\
      ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove299 v22386/EN.Certific\
      ate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove320 v224\
      73/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
      skMove341 v25515/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMov\
      es.Part0002.maskMove378 v25573/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0003.maskMove415 v28583/EN.Certificate.ReplayGluingRows.Block093.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove446 v28836/EN.Certificate.ReplayGluingRo\
      ws.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove469 v35282/EN.Certificate.\
      ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove489 v35333/E\
      N.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
      ve508 v28649/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.P\
      art0004.maskMove532 v28914/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1\
      b7.MaskMoves.Part0004.maskMove557 v35384/EN.Certificate.ReplayGluingRows.Block093.Shared\
      Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove590 v35445/EN.Certificate.ReplayGluingRows.B\
      lock093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove623;v12564/EN.Certificate.Repl\
      ayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove48 v12700/EN.Cer\
      tificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove60 \
      v12940/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      1.maskMove131 v13299/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mas\
      kMoves.Part0001.maskMove211"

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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template50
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template50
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template51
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template52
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template51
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template52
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template51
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

end EN.Certificate.ReplayGluingRows.Block093.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block093.Rows024From000

open EN.Certificate.ReplayGluingRows.Block093
    EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 028 starting at column 000. -/
noncomputable def Row028From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v24236 v26458 v26650 v28234 v26650 v28234 v35155 v35186 v27013 v36\
    814 v31015 v37913 v31015 v37913 v38026 v43675;v12562 v12702 v12921 v13280;v22196 v22296 v2537\
    6 v25412 v22372 v22459 v25495 v25553 v28546 v28799 v35267 v35318 v28612 v28877 v35369 v35430;v\
    12585 v12732 v12997 v13356;v22218 v22318 v25385 v25421 v22390 v22477 v25520 v25578 v28571 v288\
    24 v35278 v35329 v28637 v28902 v35380 v35441;v12581 v12727 v12953 v13312"

/-- The serialization and relabeling witnesses for row 028 from column 000. -/
noncomputable def Row028From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v24236/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove233 v26458/EN.Certificate.ReplayGluingRows.Block093.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove253 v26650/EN.Certificate.ReplayGluingRows.Block093.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v28234/EN.Certificate.ReplayGluingRows.Blo\
    ck093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove296 v26650/EN.Certificate.ReplayGluing\
    Rows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove315 v28234/EN.Certificate.Repl\
    ayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove336 v35155/EN.Certific\
    ate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove370 v35186/EN.\
    Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove407 v2\
    7013/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve443 v36814/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove465 v31015/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove485 v37913/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove504 v31015/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove528 v37913/EN.Certificate.ReplayGluingRows.Block093.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove553 v38026/EN.Certificate.ReplayGluingRows.Block093.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove587 v43675/EN.Certificate.ReplayGluingRows.B\
    lock093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove620;v12562/EN.Certificate.ReplayGlui\
    ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove46 v12702/EN.Certificate.Rep\
    layGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove61 v12921/EN.Certific\
    ate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove131 v13280/EN.\
    Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove211;v2\
    2196/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve237 v22296/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove257 v25376/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove279 v25412/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove300 v22372/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove320 v22459/EN.Certificate.ReplayGluingRows.Block093.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove341 v25495/EN.Certificate.ReplayGluingRows.Block093.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove378 v25553/EN.Certificate.ReplayGluingRows.B\
    lock093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove415 v28546/EN.Certificate.ReplayGlui\
    ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove446 v28799/EN.Certificate.Re\
    playGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove469 v35267/EN.Certif\
    icate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove489 v35318/E\
    N.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove508 \
    v28612/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move532 v28877/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove557 v35369/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove590 v35430/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove623;v12585/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove47 v12732/EN.Certificate.ReplayGluingRows.Block093.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove60 v12997/EN.Certificate.ReplayGluingRows.Block093.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove132 v13356/EN.Certificate.ReplayGluingRows.B\
    lock093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove212;v22218/EN.Certificate.ReplayGlui\
    ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove237 v22318/EN.Certificate.Re\
    playGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove257 v25385/EN.Certif\
    icate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 v25421/E\
    N.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove299 \
    v22390/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move321 v22477/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove342 v25520/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove379 v25578/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove416 v28571/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove446 v28824/EN.Certificate.ReplayGluingRows.Block093.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove469 v35278/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove489 v35329/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove508 v28637/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove532 v28902/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove557 v35380/EN.Cert\
    ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove590 v35441\
    /EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove62\
    3;v12581/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove47 v12727/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove60 v12953/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove132 v13312/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove212"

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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template50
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template51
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template52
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template51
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template52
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template51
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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03245 v03491;v06733 v06933 v08122 v08212;v03260 v03506;v06803 v0\
    7003 v08132 v08222;v03195 v03441"

/-- The serialization and relabeling witnesses for row 029 from column 000. -/
noncomputable def Row029From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03245/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove17 v03491/EN.Certificate.ReplayGluingRows.Block093.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove33;v06733/EN.Certificate.ReplayGluingRows.Block093.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove93 v06933/EN.Certificate.ReplayGluingRows.Block\
    093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove120 v08122/EN.Certificate.ReplayGluingRo\
    ws.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove167 v08212/EN.Certificate.Replay\
    GluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove200;v03260/EN.Certificat\
    e.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove17 v03506/EN.Cer\
    tificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove33;v06803\
    /EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove9\
    3 v07003/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove120 v08132/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove166 v08222/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove199;v03195/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove18 v03441/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove34"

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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template53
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template54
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template53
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template54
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template53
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

end EN.Certificate.ReplayGluingRows.Block093.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block093.Rows024From000

open EN.Certificate.ReplayGluingRows.Block093
    EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 030 starting at column 000. -/
noncomputable def Row030From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v17247 v17270 v17403 v17437 v17403 v17437 v17632 v17649 v25445 v\
    25474 v25509 v25567 v25509 v25567 v25597 v25616;v06739 v06939 v08131 v08221;v17249 v17272 v174\
    05 v17439 v17416 v17450 v17634 v17651 v25447 v25476 v25511 v25569 v25524 v25582 v25598 v25617;\
    v06727 v06927 v08100 v08190"

/-- The serialization and relabeling witnesses for row 030 from column 000. -/
noncomputable def Row030From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v17247/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove238 v17270/EN.Certificate.ReplayGluingRows.Block093.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove258 v17403/EN.Certificate.ReplayGluingRows.Block093.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v17437/EN.Certificate.ReplayGluingRows.B\
    lock093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove301 v17403/EN.Certificate.ReplayGlui\
    ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove322 v17437/EN.Certificate.Re\
    playGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove343 v17632/EN.Certif\
    icate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove380 v17649/E\
    N.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove417 \
    v25445/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move447 v25474/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove470 v25509/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove490 v25567/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove509 v25509/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove533 v25567/EN.Certificate.ReplayGluingRows.Block093.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove558 v25597/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove592 v25616/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove625;v06739/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove50 v06939/EN.Certificate.R\
    eplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove62 v08131/EN.Certif\
    icate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove133 v08221/E\
    N.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove213;\
    v17249/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move238 v17272/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove258 v17405/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove280 v17439/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove301 v17416/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove322 v17450/EN.Certificate.ReplayGluingRows.Block093.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove343 v17634/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove380 v17651/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove417 v25447/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove447 v25476/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove470 v25511/EN.Cert\
    ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove490 v25569\
    /EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove50\
    9 v25524/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove533 v25582/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove558 v25598/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove591 v25617/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove624;v06727/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove50 v06927/EN.Certificate.ReplayGluingRows.Block093.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove62 v08100/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove134 v08190/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove214"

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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template55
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template56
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template55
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template56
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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03273 v03519;v06809 v07009 v08136 v08226;v03216 v03462"

/-- The serialization and relabeling witnesses for row 031 from column 000. -/
noncomputable def Row031From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03273/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0000.maskMove17 v03519/EN.Certificate.ReplayGluingRows.Block093.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0000.maskMove33;v06809/EN.Certificate.ReplayGluingRows.Block093.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove93 v07009/EN.Certificate.ReplayGluingRows.Blo\
    ck093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove120 v08136/EN.Certificate.ReplayGluing\
    Rows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove167 v08226/EN.Certificate.Repl\
    ayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove200;v03216/EN.Certific\
    ate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove18 v03462/EN.C\
    ertificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove34"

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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template53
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template54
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template53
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

end EN.Certificate.ReplayGluingRows.Block093.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block093.Rows032From000

open EN.Certificate.ReplayGluingRows.Block093
    EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 032 starting at column 000. -/
noncomputable def Row032From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v17253 v17276 v17417 v17451 v17417 v17451 v17635 v17652 v2545\
    0 v25479 v25527 v25585 v25527 v25585 v25599 v25618;v06791 v06991 v08106 v08196"

/-- The serialization and relabeling witnesses for row 032 from column 000. -/
noncomputable def Row032From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v17253/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove238 v17276/EN.Certificate.ReplayGluingRows.Block093.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove258 v17417/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v17451/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove301 v17417/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove322 v17451/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove343 v17635/EN.Cert\
    ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove380 v17652\
    /EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove41\
    7 v25450/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove447 v25479/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove470 v25527/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove490 v25585/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove509 v25527/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove533 v25585/EN.Certificate.ReplayGluingRows.Block093.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove558 v25599/EN.Certificate.ReplayGluingRows.Block\
    093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove591 v25618/EN.Certificate.ReplayGluingRo\
    ws.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove624;v06791/EN.Certificate.Replay\
    GluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove50 v06991/EN.Certificate\
    .ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove62 v08106/EN.Cert\
    ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove134 v08196\
    /EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove21\
    4"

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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template55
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template56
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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03162 v03408"

/-- The serialization and relabeling witnesses for row 033 from column 000. -/
noncomputable def Row033From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03162/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove17 v03408/EN.Certificate.ReplayGluingRows.Block093.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove33"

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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template53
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

end EN.Certificate.ReplayGluingRows.Block093.Rows032From000
end
end
end

/- ENReplay.Batches.GluingBlock093.B0000 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block093.Rows000From000

open EN.Certificate.ReplayGluingRows.Block093
    EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 000 starting at column 000. -/
noncomputable def Row000From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    "v01430 v02260;v01388 v02181;v01351 v02128;v02526 v02738;v02539 v02751;v02539 v02675;v02696 v03\
    000;v02751 v03076;v02607 v02903;v02751 v02979;v05532 v06452 v08385 v08963;v05609 v06543 v0841\
    1 v08995;v05672 v06641 v08458 v09068;v02527 v02745;v05442 v05602 v07607 v07691;v02540 v02761;v\
    05485 v05672 v07616 v07700;v02542 v02690;v05435 v05567 v07581 v07665;v05459 v05630 v07612 v076\
    96;v09496 v09785 v09581 v09960;v09504 v09774 v09593 v09974;v09501 v09770 v09586 v09967;v09504 \
    v09781 v09553 v09953;v09513 v09827 v12780 v13089;v09541 v09988 v12789 v13098;v09560 v10002 v12\
    773 v13082;v09548 v09918 v12766 v13075;v09553 v09953 v12785 v13094;v02711 v03015;v05574 v0577\
    3 v07801 v08001;v02761 v03085;v05672 v05816 v07854 v08054;v02614 v02918"

/-- The serialization and relabeling witnesses for row 000 from column 000. -/
noncomputable def Row000From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    "v01430/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move0 v02260/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove21;v01388/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove0 v02181/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove21;v01351/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove1 v02128/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove22;v02526/EN.Certificate.ReplayGluingRows.Block093.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove3 v02738/EN.Certificate.ReplayGluingRows.Block093.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove24;v02539/EN.Certificate.ReplayGluingRows.Blo\
    ck093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove3 v02751/EN.Certificate.ReplayGluingRo\
    ws.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove24;v02539/EN.Certificate.ReplayG\
    luingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove7 v02675/EN.Certificate.R\
    eplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove23;v02696/EN.Certif\
    icate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove10 v03000/EN\
    .Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove25;v0\
    2751/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve9 v03076/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove25;v02607/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove9 v02903/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove25;v02751/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove10 v02979/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0000.maskMove26;v05532/EN.Certificate.ReplayGluingRows.Block093.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0000.maskMove63 v06452/EN.Certificate.ReplayGluingRows.Block093.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove95 v08385/EN.Certificate.ReplayGluingRows.Blo\
    ck093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove136 v08963/EN.Certificate.ReplayGluing\
    Rows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove170;v05609/EN.Certificate.Repl\
    ayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove63 v06543/EN.Certifica\
    te.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove95 v08411/EN.Ce\
    rtificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove135 v089\
    95/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    169;v05672/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove63 v06641/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove95 v08458/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove136 v09068/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove170;v02527/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove3 v02745/EN.Certificate.ReplayGluingRows.Block093.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove24;v05442/EN.Certificate.ReplayGluingRows.Block093\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove68 v05602/EN.Certificate.ReplayGluingRows.B\
    lock093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove104 v07607/EN.Certificate.ReplayGlui\
    ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove141 v07691/EN.Certificate.Re\
    playGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove175;v02540/EN.Certif\
    icate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove3 v02761/EN.\
    Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove24;v05\
    485/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
    e68 v05672/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove104 v07616/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove141 v07700/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove175;v02542/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove7 v02690/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove23;v05435/EN.Certificate.ReplayGluingRows.Block093.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove69 v05567/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove104 v07581/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove140 v07665/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove174;v05459/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove69 v05630/EN.Certi\
    ficate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove104 v07612/\
    EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove14\
    1 v07696/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove175;v09496/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove71 v09785/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove107 v09581/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove145 v09960/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove178;v09504/EN.Certificate.ReplayGluingRows.Block093.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove72 v09774/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove107 v09593/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove145 v09974/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove178;v09501/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove73 v09770/EN.Certi\
    ficate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove105 v09586/\
    EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove14\
    5 v09967/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove178;v09504/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove71 v09781/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove106 v09553/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove144 v09953/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove178;v09513/EN.Certificate.ReplayGluingRows.Block093.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove77 v09827/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v12780/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove147 v13089/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove180;v09541/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove77 v09988/EN.Certi\
    ficate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v12789/\
    EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove14\
    7 v13098/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove180;v09560/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove77 v10002/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove109 v12773/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove147 v13082/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove180;v09548/EN.Certificate.ReplayGluingRows.Block093.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove77 v09918/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v12766/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove147 v13075/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove180;v09553/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove77 v09953/EN.Certi\
    ficate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v12785/\
    EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove14\
    7 v13094/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove180;v02711/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove10 v03015/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove25;v05574/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove79 v05773/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0000.maskMove110 v07801/EN.Certificate.ReplayGluingRows.Block093.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove149 v08001/EN.Certificate.ReplayGluingRows.Block093\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove182;v02761/EN.Certificate.ReplayGluingRows.\
    Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove9 v03085/EN.Certificate.ReplayGluin\
    gRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove25;v05672/EN.Certificate.Repl\
    ayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove79 v05816/EN.Certifica\
    te.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove110 v07854/EN.C\
    ertificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove149 v08\
    054/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMov\
    e182;v02614/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove9 v02918/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove25"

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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template0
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template0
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template0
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template9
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template9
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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
    ";v01372 v02149;v01309 v02065;v02539 v02751;v02513 v02772;v02526 v02696;v02675 v02979;v027\
      17 v03055;v02586 v02882;v02738 v03000;v05511 v06424 v08357 v08928;v05588 v06515 v08398 v\
      08976;v05630 v06571 v08424 v09014;v02542 v02766;v05435 v05609 v07616 v07700;v02514 v0277\
      9;v05478 v05679 v07623 v07707;v02527 v02711;v05442 v05574 v07588 v07672;v05459 v05637 v0\
      7616 v07700;v09501 v09796 v09586 v10023;v09492 v09792 v09600 v10044;v09496 v09785 v0960\
      7 v10037;v09504 v09774 v09560 v10002;v09527 v09848 v12773 v13082;v09586 v10023 v12822 v1\
      3131;v09600 v10044 v12818 v13127;v09567 v09939 v12806 v13115;v09593 v09974 v12773 v13082\
      \x3bv02690 v02994;v05567 v05766 v07815 v08015;v02727 v03070;v05665 v05809 v07861 v08061;\
      v02596 v02897"

/-- The serialization and relabeling witnesses for row 001 from column 000. -/
noncomputable def Row001From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";v01372/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mas\
    kMove0 v02149/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove21;v01309/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove1 v02065/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove22;v02539/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove2 v02751/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove23;v02513/EN.Certificate.ReplayGluingRows.Block093.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove5 v02772/EN.Certificate.ReplayGluingRows.Block093.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove24;v02526/EN.Certificate.ReplayGluingRows.Bl\
    ock093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove5 v02696/EN.Certificate.ReplayGluingR\
    ows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove23;v02675/EN.Certificate.Replay\
    GluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove10 v02979/EN.Certificate\
    .ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove25;v02717/EN.Cert\
    ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove9 v03055/E\
    N.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove25;v\
    02586/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove9 v02882/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove25;v02738/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove9 v03000/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove26;v05511/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove63 v06424/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove95 v08357/EN.Certificate.ReplayGluingRows.Block093.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove136 v08928/EN.Certificate.ReplayGluingRows.Block093\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove170;v05588/EN.Certificate.ReplayGluingRows.\
    Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove63 v06515/EN.Certificate.ReplayGlui\
    ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove95 v08398/EN.Certificate.Rep\
    layGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove135 v08976/EN.Certifi\
    cate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove169;v05630/EN\
    .Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove63 v0\
    6571/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve95 v08424/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001\
    .maskMove136 v09014/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove170;v02542/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove2 v02766/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove23;v05435/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove68 v05609/EN.Certificate.ReplayGluingRows.Block093.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove104 v07616/EN.Certificate.ReplayGluingRows.Block0\
    93.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove140 v07700/EN.Certificate.ReplayGluingRow\
    s.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove174;v02514/EN.Certificate.ReplayG\
    luingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove5 v02779/EN.Certificate.R\
    eplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove24;v05478/EN.Certif\
    icate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove68 v05679/EN\
    .Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove104 v\
    07623/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
    ove141 v07707/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove175;v02527/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0000.maskMove5 v02711/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove23;v05442/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove69 v05574/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove104 v07588/EN.Certificate.ReplayGluingRows.Block093.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove140 v07672/EN.Certificate.ReplayGluingRows.Bloc\
    k093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove174;v05459/EN.Certificate.ReplayGluingR\
    ows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove68 v05637/EN.Certificate.Replay\
    GluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove104 v07616/EN.Certificat\
    e.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove142 v07700/EN.Ce\
    rtificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove176;v095\
    01/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    72 v09796/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove105 v09586/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0001.maskMove144 v10023/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0001.maskMove178;v09492/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove72 v09792/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove106 v09600/EN.Certificate.ReplayGluingRows.Block093.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove144 v10044/EN.Certificate.ReplayGluingRows.Block\
    093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove178;v09496/EN.Certificate.ReplayGluingRo\
    ws.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove76 v09785/EN.Certificate.ReplayG\
    luingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove105 v09607/EN.Certificate\
    .ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove145 v10037/EN.Cer\
    tificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove178;v0950\
    4/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove7\
    5 v09774/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove106 v09560/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove144 v10002/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove178;v09527/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove77 v09848/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove109 v12773/EN.Certificate.ReplayGluingRows.Block093.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove146 v13082/EN.Certificate.ReplayGluingRows.Block0\
    93.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove179;v09586/EN.Certificate.ReplayGluingRow\
    s.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove77 v10023/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v12822/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove147 v13131/EN.Cert\
    ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove180;v09600\
    /EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove7\
    7 v10044/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove109 v12818/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove147 v13127/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove180;v09567/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove78 v09939/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove109 v12806/EN.Certificate.ReplayGluingRows.Block093.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove146 v13115/EN.Certificate.ReplayGluingRows.Block0\
    93.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove179;v09593/EN.Certificate.ReplayGluingRow\
    s.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove78 v09974/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v12773/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove148 v13082/EN.Cert\
    ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove181;v02690\
    /EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove1\
    0 v02994/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove25;v05567/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove79 v05766/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove110 v07815/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove149 v08015/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove182;v02727/EN.Certificate.ReplayGluingRows.Block093.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove9 v03070/EN.Certificate.ReplayGluingRows.Block093.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove25;v05665/EN.Certificate.ReplayGluingRows.Bl\
    ock093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove79 v05809/EN.Certificate.ReplayGluing\
    Rows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove110 v07861/EN.Certificate.Repl\
    ayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove149 v08061/EN.Certific\
    ate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove182;v02596/EN.\
    Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove9 v028\
    97/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    25"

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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template0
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template0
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template9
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template9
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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

end EN.Certificate.ReplayGluingRows.Block093.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block093.Rows000From000

open EN.Certificate.ReplayGluingRows.Block093
    EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 002 starting at column 000. -/
noncomputable def Row002From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;v01293 v02049;v02539 v02675;v02526 v02696;v02539 v02662;v02662 v02958;v02641 v03034;v02565 v\
    02861;v02675 v02958;v05497 v06410 v08344 v08915;v05546 v06466 v08350 v08921;v05567 v06494 v083\
    78 v08956;v02546 v02685;v05428 v05595 v07581 v07665;v02530 v02706;v05471 v05658 v07588 v07672;\
    v02546 v02669;v05428 v05560 v07577 v07661;v05454 v05623 v07581 v07665;v09504 v09774 v09553 v09\
    925;v09496 v09785 v09567 v09939;v09504 v09781 v09560 v09932;v09501 v09770 v09548 v09918;v0952\
    7 v09841 v12766 v13075;v09593 v10016 v12812 v13121;v09607 v10037 v12806 v13115;v09560 v09932 v\
    12802 v13111;v09586 v09967 v12766 v13075;v02669 v02973;v05560 v05759 v07794 v07994;v02651 v030\
    49;v05651 v05802 v07835 v08035;v02575 v02876"

/-- The serialization and relabeling witnesses for row 002 from column 000. -/
noncomputable def Row002From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;v01293/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove0 v02049/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    000.maskMove21;v02539/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0000.maskMove6 v02675/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove24;v02526/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove4 v02696/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove24;v02539/EN.Certificate.ReplayGluingRows.Block093.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove8 v02662/EN.Certificate.ReplayGluingRows.Block093\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove24;v02662/EN.Certificate.ReplayGluingRows.B\
    lock093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove9 v02958/EN.Certificate.ReplayGluing\
    Rows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove25;v02641/EN.Certificate.Repla\
    yGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove9 v03034/EN.Certificate\
    .ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove25;v02565/EN.Cert\
    ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove9 v02861/E\
    N.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove25;v\
    02675/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove9 v02958/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove26;v05497/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove63 v06410/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove95 v08344/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove135 v08915/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove169;v05546/EN.Certificate.ReplayGluingRows.Block093.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove63 v06466/EN.Certificate.ReplayGluingRows.Block0\
    93.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove95 v08350/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove135 v08921/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove169;v05567/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove63 v06494/EN.Certi\
    ficate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove95 v08378/E\
    N.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove135 \
    v08956/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move169;v02546/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    000.maskMove6 v02685/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove24;v05428/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove68 v05595/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove104 v07581/EN.Certificate.ReplayGluingRows.Block093.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove141 v07665/EN.Certificate.ReplayGluingRows.Block093.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove175;v02530/EN.Certificate.ReplayGluingRows.Blo\
    ck093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove4 v02706/EN.Certificate.ReplayGluingRo\
    ws.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove24;v05471/EN.Certificate.ReplayG\
    luingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove68 v05658/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove104 v07588/EN.Cert\
    ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove141 v07672\
    /EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove17\
    5;v02546/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove8 v02669/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    000.maskMove24;v05428/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0000.maskMove69 v05560/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove104 v07577/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove141 v07661/EN.Certificate.ReplayGluingRows.Block093.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove175;v05454/EN.Certificate.ReplayGluingRows.Block093.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove68 v05623/EN.Certificate.ReplayGluingRows.Bl\
    ock093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove104 v07581/EN.Certificate.ReplayGluin\
    gRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove143 v07665/EN.Certificate.Rep\
    layGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove177;v09504/EN.Certifi\
    cate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove70 v09774/EN.\
    Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove108 v0\
    9553/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve145 v09925/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove178;v09496/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove74 v09785/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove108 v09567/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove145 v09939/EN.Certificate.ReplayGluingRows.Block093.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0001.maskMove178;v09504/EN.Certificate.ReplayGluingRows.Block093.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove74 v09781/EN.Certificate.ReplayGluingRows.Blo\
    ck093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove105 v09560/EN.Certificate.ReplayGluing\
    Rows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove145 v09932/EN.Certificate.Repl\
    ayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove178;v09501/EN.Certific\
    ate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove75 v09770/EN.C\
    ertificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove106 v09\
    548/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMov\
    e145 v09918/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001\
    .maskMove178;v09527/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove78 v09841/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove109 v12766/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove146 v13075/EN.Certificate.ReplayGluingRows.Block093.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove179;v09593/EN.Certificate.ReplayGluingRows.Block093.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove77 v10016/EN.Certificate.ReplayGluingRows.Bloc\
    k093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v12812/EN.Certificate.ReplayGluingR\
    ows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove147 v13121/EN.Certificate.Repla\
    yGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove180;v09607/EN.Certifica\
    te.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove77 v10037/EN.Ce\
    rtificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v128\
    06/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    147 v13115/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove180;v09560/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove78 v09932/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove109 v12802/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0001.maskMove147 v13111/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0001.maskMove180;v09586/EN.Certificate.ReplayGluingRows.Block093.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove78 v09967/EN.Certificate.ReplayGluingRows.Block\
    093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v12766/EN.Certificate.ReplayGluingRo\
    ws.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove148 v13075/EN.Certificate.Replay\
    GluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove181;v02669/EN.Certificat\
    e.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove9 v02973/EN.Cert\
    ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove25;v05560/\
    EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove79 \
    v05759/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move110 v07794/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove149 v07994/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove182;v02651/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove9 v03049/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove25;v05651/EN.Certificate.ReplayGluingRows.Block093.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove79 v05802/EN.Certificate.ReplayGluingRows.Block093.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove110 v07835/EN.Certificate.ReplayGluingRows.Blo\
    ck093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove149 v08035/EN.Certificate.ReplayGluing\
    Rows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove182;v02575/EN.Certificate.Repl\
    ayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove9 v02876/EN.Certificat\
    e.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove25"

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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template0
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template9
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template9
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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
    ";;;v01430 v02260;v01388 v02181;v01351 v02128;v02696 v03000;v02751 v03076;v02751 v02979;v0\
      2607 v02903;v09527 v09659 v10319 v10586;v09586 v09739 v10326 v10607;v09593 v09685 v1034\
      0 v10593;v01433 v02266;v05037 v05332 v07451 v07541;v01391 v02187;v05055 v05395 v07462 v0\
      7552;v01357 v02138;v05008 v05255 v07425 v07515;v05055 v05360 v07457 v07547;v05471 v0832\
      5 v06375 v08880;v05459 v08284 v06326 v08782;v05435 v08260 v06291 v08740;v05485 v08320 v0\
      6389 v08873;v06347 v08824 v09161 v12114;v06368 v08894 v09147 v12125;v06319 v08789 v0913\
      5 v12072;v06242 v08698 v09118 v12049;v06389 v08873 v09173 v12120;v02711 v03015;v05574 v0\
      5773 v07801 v08001;v02761 v03085;v05672 v05816 v07854 v08054;v02766 v02994"

/-- The serialization and relabeling witnesses for row 003 from column 000. -/
noncomputable def Row003From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;v01430/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove11 v02260/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove27;v01388/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove11 v02181/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove27;v01351/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0000.maskMove12 v02128/EN.Certificate.ReplayGluingRows.Block093.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0000.maskMove28;v02696/EN.Certificate.ReplayGluingRows.Block093.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove16 v03000/EN.Certificate.ReplayGluingRows.Blo\
    ck093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove31;v02751/EN.Certificate.ReplayGluingR\
    ows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove15 v03076/EN.Certificate.Replay\
    GluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove31;v02751/EN.Certificate\
    .ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove16 v02979/EN.Cert\
    ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove32;v02607/\
    EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove15 \
    v02903/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move31;v09527/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove64 v09659/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove96 v10319/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove137 v10586/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove171;v09586/EN.Certificate.ReplayGluingRows.Block093.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove64 v09739/EN.Certificate.ReplayGluingRows.Block093.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove97 v10326/EN.Certificate.ReplayGluingRows.Bloc\
    k093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove137 v10607/EN.Certificate.ReplayGluingR\
    ows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove171;v09593/EN.Certificate.Repla\
    yGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove65 v09685/EN.Certificat\
    e.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove97 v10340/EN.Cer\
    tificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove137 v1059\
    3/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove1\
    71;v01433/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove11 v02266/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove27;v05037/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove81 v05332/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove111 v07451/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove150 v07541/EN.Certificate.ReplayGluingRows.Block093.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove183;v01391/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove11 v02187/EN.Certificate.ReplayGluingRows.\
    Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove27;v05055/EN.Certificate.ReplayGlui\
    ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove80 v05395/EN.Certificate.Rep\
    layGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove111 v07462/EN.Certifi\
    cate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove150 v07552/EN\
    .Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove183;v\
    01357/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove12 v02138/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove28;v05008/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove80 v05255/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove111 v07425/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove151 v07515/EN.Certificate.ReplayGluingRows.Block093.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove184;v05055/EN.Certificate.ReplayGluingRows.Block093.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove81 v05360/EN.Certificate.ReplayGluingRows.Bloc\
    k093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove111 v07457/EN.Certificate.ReplayGluingR\
    ows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove150 v07547/EN.Certificate.Repla\
    yGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove183;v05471/EN.Certifica\
    te.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove82 v08325/EN.Ce\
    rtificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove113 v063\
    75/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    154 v08880/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove187;v05459/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove82 v08284/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove113 v06326/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0001.maskMove154 v08782/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0001.maskMove187;v05435/EN.Certificate.ReplayGluingRows.Block093.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove82 v08260/EN.Certificate.ReplayGluingRows.Block\
    093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove112 v06291/EN.Certificate.ReplayGluingRo\
    ws.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove154 v08740/EN.Certificate.Replay\
    GluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove187;v05485/EN.Certificat\
    e.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove82 v08320/EN.Cer\
    tificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove113 v0638\
    9/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove1\
    54 v08873/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove187;v06347/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove84 v08824/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove114 v09161/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove155 v12114/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove188;v06368/EN.Certificate.ReplayGluingRows.Block093.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v08894/EN.Certificate.ReplayGluingRows.Block0\
    93.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove114 v09147/EN.Certificate.ReplayGluingRow\
    s.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove155 v12125/EN.Certificate.ReplayG\
    luingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove188;v06319/EN.Certificate\
    .ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v08789/EN.Cert\
    ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove114 v09135\
    /EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove15\
    5 v12072/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove188;v06242/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove84 v08698/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove114 v09118/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove156 v12049/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove189;v06389/EN.Certificate.ReplayGluingRows.Block093.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v08873/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove114 v09173/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove155 v12120/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove188;v02711/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove16 v03015/EN.Certi\
    ficate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove31;v05574/E\
    N.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove92 v\
    05773/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove119 v07801/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove165 v08001/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0001.maskMove198;v02761/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove15 v03085/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove31;v05672/EN.Certificate.ReplayGluingRows.Block093.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove92 v05816/EN.Certificate.ReplayGluingRows.Block093.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove119 v07854/EN.Certificate.ReplayGluingRows.Blo\
    ck093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove165 v08054/EN.Certificate.ReplayGluing\
    Rows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove198;v02766/EN.Certificate.Repl\
    ayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove16 v02994/EN.Certifica\
    te.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove32"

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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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

end EN.Certificate.ReplayGluingRows.Block093.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block093.Rows000From000

open EN.Certificate.ReplayGluingRows.Block093
    EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 004 starting at column 000. -/
noncomputable def Row004From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;v01372 v02149;v01309 v02065;v02675 v02979;v02717 v03055;v02738 v03000;v02586 v02882;v0951\
    3 v09638 v10366 v10649;v09541 v09713 v10380 v10712;v09553 v09692 v10392 v10677;v01394 v02191;v\
    05030 v05325 v07462 v07552;v01375 v02155;v05044 v05388 v07469 v07559;v01315 v02075;v05001 v052\
    48 v07432 v07522;v05051 v05353 v07462 v07552;v05454 v08291 v06312 v08796;v05449 v08274 v06298 \
    v08761;v05421 v08239 v06263 v08719;v05459 v08284 v06319 v08789;v06305 v08768 v09135 v12072;v06\
    312 v08796 v09130 v12079;v06298 v08761 v09125 v12062;v06221 v08670 v09099 v12030;v06326 v0878\
    2 v09135 v12072;v02690 v02994;v05567 v05766 v07815 v08015;v02727 v03070;v05665 v05809 v07861 v\
    08061;v02745 v03015"

/-- The serialization and relabeling witnesses for row 004 from column 000. -/
noncomputable def Row004From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;v01372/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part\
      0000.maskMove11 v02149/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.M\
      askMoves.Part0000.maskMove27;v01309/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb\
      657caa4c1b7.MaskMoves.Part0000.maskMove12 v02065/EN.Certificate.ReplayGluingRows.Block09\
      3.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove28;v02675/EN.Certificate.ReplayGluin\
      gRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove16 v02979/EN.Certificat\
      e.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove31;v02717/\
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
      ove15 v03055/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.P\
      art0000.maskMove31;v02738/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b\
      7.MaskMoves.Part0000.maskMove15 v03000/EN.Certificate.ReplayGluingRows.Block093.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0000.maskMove32;v02586/EN.Certificate.ReplayGluingRows.Bloc\
      k093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove15 v02882/EN.Certificate.ReplayGl\
      uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove31;v09513/EN.Certifi\
      cate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove64 v096\
      38/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
      skMove96 v10366/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMove\
      s.Part0001.maskMove137 v10649/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa\
      4c1b7.MaskMoves.Part0001.maskMove171;v09541/EN.Certificate.ReplayGluingRows.Block093.Sha\
      redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove64 v09713/EN.Certificate.ReplayGluingRows\
      .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove96 v10380/EN.Certificate.Rep\
      layGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove137 v10712/EN.C\
      ertificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove1\
      71;v09553/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part\
      0000.maskMove64 v09692/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.M\
      askMoves.Part0000.maskMove97 v10392/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb\
      657caa4c1b7.MaskMoves.Part0001.maskMove138 v10677/EN.Certificate.ReplayGluingRows.Block0\
      93.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove171;v01394/EN.Certificate.ReplayGlu\
      ingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove12 v02191/EN.Certific\
      ate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove28;v0503\
      0/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mas\
      kMove81 v05325/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0000.maskMove111 v07462/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0001.maskMove151 v07552/EN.Certificate.ReplayGluingRows.Block093.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove184;v01375/EN.Certificate.ReplayGluingRows\
      .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove11 v02155/EN.Certificate.Rep\
      layGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove27;v05044/EN.Ce\
      rtificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove8\
      0 v05388/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      000.maskMove111 v07469/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.M\
      askMoves.Part0001.maskMove150 v07559/EN.Certificate.ReplayGluingRows.Block093.SharedRows\
      b657caa4c1b7.MaskMoves.Part0001.maskMove183;v01315/EN.Certificate.ReplayGluingRows.Block\
      093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove12 v02075/EN.Certificate.ReplayGlu\
      ingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove28;v05001/EN.Certific\
      ate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove80 v0524\
      8/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mas\
      kMove111 v07432/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMove\
      s.Part0001.maskMove151 v07522/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa\
      4c1b7.MaskMoves.Part0001.maskMove184;v05051/EN.Certificate.ReplayGluingRows.Block093.Sha\
      redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove80 v05353/EN.Certificate.ReplayGluingRows\
      .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove111 v07462/EN.Certificate.Re\
      playGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove153 v07552/EN.\
      Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
      186;v05454/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0000.maskMove82 v08291/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.\
      MaskMoves.Part0000.maskMove113 v06312/EN.Certificate.ReplayGluingRows.Block093.SharedRow\
      sb657caa4c1b7.MaskMoves.Part0001.maskMove154 v08796/EN.Certificate.ReplayGluingRows.Bloc\
      k093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove187;v05449/EN.Certificate.ReplayG\
      luingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove82 v08274/EN.Certif\
      icate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove113 v0\
      6298/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
      maskMove154 v08761/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
      oves.Part0001.maskMove187;v05421/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0000.maskMove82 v08239/EN.Certificate.ReplayGluingRows.Block093.S\
      haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove112 v06263/EN.Certificate.ReplayGluingR\
      ows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove154 v08719/EN.Certificate\
      .ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove187;v05459/\
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
      ove83 v08284/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.P\
      art0000.maskMove112 v06319/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1\
      b7.MaskMoves.Part0001.maskMove154 v08789/EN.Certificate.ReplayGluingRows.Block093.Shared\
      Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove187;v06305/EN.Certificate.ReplayGluingRows.B\
      lock093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v08768/EN.Certificate.Repla\
      yGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove114 v09135/EN.Cer\
      tificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove15\
      6 v12072/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      001.maskMove189;v06312/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.M\
      askMoves.Part0000.maskMove84 v08796/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb\
      657caa4c1b7.MaskMoves.Part0000.maskMove114 v09130/EN.Certificate.ReplayGluingRows.Block0\
      93.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove155 v12079/EN.Certificate.ReplayGlu\
      ingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove188;v06298/EN.Certifi\
      cate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v087\
      61/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
      skMove114 v09125/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMov\
      es.Part0001.maskMove155 v12062/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0001.maskMove188;v06221/EN.Certificate.ReplayGluingRows.Block093.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v08670/EN.Certificate.ReplayGluingRow\
      s.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove114 v09099/EN.Certificate.R\
      eplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove156 v12030/EN\
      .Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMov\
      e189;v06326/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Pa\
      rt0000.maskMove84 v08782/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0000.maskMove114 v09135/EN.Certificate.ReplayGluingRows.Block093.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0001.maskMove158 v12072/EN.Certificate.ReplayGluingRows.Blo\
      ck093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove191;v02690/EN.Certificate.Replay\
      GluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove16 v02994/EN.Certi\
      ficate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove31;v0\
      5567/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
      maskMove92 v05766/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMo\
      ves.Part0000.maskMove119 v07815/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657c\
      aa4c1b7.MaskMoves.Part0001.maskMove165 v08015/EN.Certificate.ReplayGluingRows.Block093.S\
      haredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove198;v02727/EN.Certificate.ReplayGluingR\
      ows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove15 v03070/EN.Certificate.\
      ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove31;v05665/EN\
      .Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
      e92 v05809/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0000.maskMove119 v07861/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0001.maskMove165 v08061/EN.Certificate.ReplayGluingRows.Block093.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0001.maskMove198;v02745/EN.Certificate.ReplayGluingRows.Blo\
      ck093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove15 v03015/EN.Certificate.ReplayG\
      luingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove32"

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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
    ";;;;;v01293 v02049;v02662 v02958;v02641 v03034;v02675 v02958;v02565 v02861;v09527 v09652 \
      v10319 v10544;v09593 v09725 v10340 v10565;v09586 v09678 v10326 v10551;v01354 v02134;v050\
      26 v05318 v07425 v07515;v01312 v02071;v05019 v05374 v07432 v07522;v01296 v02055;v04994 v\
      05241 v07420 v07510;v05030 v05346 v07425 v07515;v05428 v08267 v06235 v08705;v05421 v0823\
      9 v06221 v08670;v05416 v08234 v06214 v08663;v05435 v08260 v06242 v08698;v06270 v08726 v0\
      9118 v12049;v06277 v08754 v09105 v12056;v06263 v08719 v09099 v12030;v06214 v08663 v0909\
      4 v12025;v06291 v08740 v09118 v12049;v02669 v02973;v05560 v05759 v07794 v07994;v02651 v0\
      3049;v05651 v05802 v07835 v08035;v02685 v02973"

/-- The serialization and relabeling witnesses for row 005 from column 000. -/
noncomputable def Row005From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;v01293/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove11 v02049/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove27;v02662/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove15 v02958/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove31;v02641/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove15 v03034/EN.Certificate.ReplayGluingRows.Block093.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove31;v02675/EN.Certificate.ReplayGluingRows.Block093\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove15 v02958/EN.Certificate.ReplayGluingRows.B\
    lock093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove32;v02565/EN.Certificate.ReplayGluin\
    gRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove15 v02861/EN.Certificate.Repl\
    ayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove31;v09527/EN.Certifica\
    te.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove65 v09652/EN.Ce\
    rtificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove96 v1031\
    9/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove1\
    38 v10544/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove171;v09593/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove64 v09725/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove97 v10340/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove138 v10565/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove171;v09586/EN.Certificate.ReplayGluingRows.Block093.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove65 v09678/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove97 v10326/EN.Certificate.ReplayGluingRows.\
    Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove138 v10551/EN.Certificate.ReplayGlu\
    ingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove171;v01354/EN.Certificate.R\
    eplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove11 v02134/EN.Certif\
    icate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove27;v05026/EN\
    .Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove80 v0\
    5318/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve111 v07425/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove150 v07515/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove183;v01312/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove11 v02071/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove27;v05019/EN.Certificate.ReplayGluingRows.Block093.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove80 v05374/EN.Certificate.ReplayGluingRows.Block093.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove111 v07432/EN.Certificate.ReplayGluingRows.Bloc\
    k093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove150 v07522/EN.Certificate.ReplayGluingR\
    ows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove183;v01296/EN.Certificate.Repla\
    yGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove11 v02055/EN.Certificat\
    e.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove27;v04994/EN.Cer\
    tificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove80 v05241\
    /EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove11\
    1 v07420/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove150 v07510/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove183;v05030/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove80 v05346/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove111 v07425/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove152 v07515/EN.Certificate.ReplayGluingRows.Block093.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove185;v05428/EN.Certificate.ReplayGluingRows.Block0\
    93.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove83 v08267/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove113 v06235/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove154 v08705/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove187;v05421/EN.Cert\
    ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove83 v08239/\
    EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove11\
    3 v06221/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove154 v08670/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove187;v05416/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove82 v08234/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove113 v06214/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove154 v08663/EN.Certificate.ReplayGluingRows.Block093.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove187;v05435/EN.Certificate.ReplayGluingRows.Block0\
    93.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove83 v08260/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove113 v06242/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove154 v08698/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove187;v06270/EN.Cert\
    ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v08726/\
    EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove11\
    4 v09118/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove155 v12049/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove188;v06277/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove84 v08754/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove114 v09105/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove155 v12056/EN.Certificate.ReplayGluingRows.Block093.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove188;v06263/EN.Certificate.ReplayGluingRows.Block0\
    93.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v08719/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove114 v09099/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove155 v12030/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove188;v06214/EN.Cert\
    ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v08663/\
    EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove11\
    4 v09094/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove155 v12025/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove188;v06291/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove84 v08740/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove114 v09118/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove157 v12049/EN.Certificate.ReplayGluingRows.Block093.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove190;v02669/EN.Certificate.ReplayGluingRows.Block0\
    93.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove15 v02973/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove31;v05560/EN.Certificate.ReplayGlu\
    ingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove92 v05759/EN.Certificate.Re\
    playGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove119 v07794/EN.Certif\
    icate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove165 v07994/E\
    N.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove198;\
    v02651/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move15 v03049/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove31;v05651/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove92 v05802/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove119 v07835/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove165 v08035/EN.Certificate.ReplayGluingRows.Block093.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0001.maskMove198;v02685/EN.Certificate.ReplayGluingRows.Block093.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove15 v02973/EN.Certificate.ReplayGluingRows.Blo\
    ck093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove32"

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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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

end EN.Certificate.ReplayGluingRows.Block093.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block093.Rows000From000

open EN.Certificate.ReplayGluingRows.Block093
    EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 006 starting at column 000. -/
noncomputable def Row006From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;v03234 v03480;v03246 v03492;v03176 v03422;v03176 v03422;v09652 v10240 v10544 v10837;v096\
    78 v10259 v10551 v10844;v09725 v10264 v10565 v10858;v02702 v03006;v06284 v06536 v07801 v08001;\
    v02681 v02985;v06389 v06641 v07815 v08015;v02665 v02964;v06242 v06494 v07794 v07994;v06319 v06\
    571 v07808 v08008;v09567 v09939 v09699 v10171;v09553 v09925 v09685 v10157;v09548 v09918 v0967\
    8 v10150;v09560 v09932 v09692 v10164;v12521 v12614 v12908 v13267;v12549 v12703 v12922 v13281;v\
    12559 v12689 v12901 v13260;v12556 v12685 v12894 v13253;v12559 v12696 v12915 v13274;v03241 v034\
    87;v06729 v06929 v08118 v08208;v03253 v03499;v06799 v06999 v08127 v08217;v03191 v03437"

/-- The serialization and relabeling witnesses for row 006 from column 000. -/
noncomputable def Row006From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;v03234/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove17 v03480/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove33;v03246/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove17 v03492/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove33;v03176/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove18 v03422/EN.Certificate.ReplayGluingRows.Block093.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove34;v03176/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove20 v03422/EN.Certificate.ReplayGluingRows.\
    Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove36;v09652/EN.Certificate.ReplayGlui\
    ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove66 v10240/EN.Certificate.Rep\
    layGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove98 v10544/EN.Certific\
    ate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove139 v10837/EN.\
    Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove172;v0\
    9678/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve67 v10259/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove101 v10551/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove139 v10844/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove172;v09725/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove67 v10264/EN.Certificate.ReplayGluingRows.Block093.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove102 v10565/EN.Certificate.ReplayGluingRows.Block093.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove139 v10858/EN.Certificate.ReplayGluingRows.Blo\
    ck093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove172;v02702/EN.Certificate.ReplayGluing\
    Rows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove14 v03006/EN.Certificate.Repla\
    yGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove29;v06284/EN.Certificat\
    e.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove85 v06536/EN.Cer\
    tificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove115 v0780\
    1/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove1\
    59 v08001/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove192;v02681/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove14 v02985/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove29;v06389/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove85 v06641/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove115 v07815/EN.Certificate.ReplayGluingRows.Block093.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove159 v08015/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove192;v02665/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove13 v02964/EN.Certificate.ReplayGlu\
    ingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove29;v06242/EN.Certificate.Re\
    playGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove85 v06494/EN.Certifi\
    cate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove115 v07794/EN\
    .Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove159 v\
    07994/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
    ove192;v06319/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove85 v06571/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove115 v07808/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove159 v08008/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove192;v09567/EN.Certificate.ReplayGluingRows.Block093.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0000.maskMove87 v09939/EN.Certificate.ReplayGluingRows.Block093.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v09699/EN.Certificate.ReplayGluingRows.Bl\
    ock093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove161 v10171/EN.Certificate.ReplayGluin\
    gRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove194;v09553/EN.Certificate.Rep\
    layGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove87 v09925/EN.Certific\
    ate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v09685/EN.\
    Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove161 v1\
    0157/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve194;v09548/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove87 v09918/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove116 v09678/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove161 v10150/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove194;v09560/EN.Certificate.ReplayGluingRows.Block093.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove87 v09932/EN.Certificate.ReplayGluingRows.Block093.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v09692/EN.Certificate.ReplayGluingRows.Blo\
    ck093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove161 v10164/EN.Certificate.ReplayGluing\
    Rows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove194;v12521/EN.Certificate.Repl\
    ayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove88 v12614/EN.Certifica\
    te.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove117 v12908/EN.C\
    ertificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove163 v13\
    267/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMov\
    e196;v12549/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove88 v12703/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove118 v12922/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove163 v13281/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove196;v12559/EN.Certificate.ReplayGluingRows.Block093.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove91 v12689/EN.Certificate.ReplayGluingRows.Block093.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove118 v12901/EN.Certificate.ReplayGluingRows.Bloc\
    k093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove163 v13260/EN.Certificate.ReplayGluingR\
    ows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove196;v12556/EN.Certificate.Repla\
    yGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove91 v12685/EN.Certificat\
    e.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove118 v12894/EN.Ce\
    rtificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove163 v132\
    53/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    196;v12559/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove88 v12696/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove118 v12915/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0001.maskMove163 v13274/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0001.maskMove196;v03241/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove17 v03487/EN.Certificate.ReplayGluingRows.Block093.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove33;v06729/EN.Certificate.ReplayGluingRows.Block0\
    93.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove93 v06929/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove120 v08118/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove166 v08208/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove199;v03253/EN.Cert\
    ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove17 v03499/\
    EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove33;\
    v06799/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move93 v06999/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove120 v08127/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0001.maskMove166 v08217/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0001.maskMove199;v03191/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0000.maskMove18 v03437/EN.Certificate.ReplayGluingRows.Block093.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0000.maskMove34"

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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
    ";;;;;;;v03262 v03508;v03197 v03443;v03197 v03443;v09624 v10226 v10635 v10884;v09673 v1025\
      4 v10663 v10898;v09685 v10264 v10691 v10910;v02754 v03080;v06291 v06543 v07854 v08054;v0\
      2720 v03061;v06396 v06648 v07861 v08061;v02644 v03040;v06249 v06501 v07835 v08035;v0632\
      6 v06578 v07854 v08054;v09586 v10023 v09739 v10211;v09574 v10009 v09732 v10204;v09541 v0\
      9988 v09713 v10185;v09593 v10016 v09725 v10197;v12538 v12639 v12991 v13350;v12578 v1274\
      2 v12998 v13357;v12566 v12735 v12985 v13344;v12549 v12703 v12966 v13325;v12582 v12728 v1\
      2991 v13350;v03257 v03503;v06735 v06935 v08127 v08217;v03269 v03515;v06805 v07005 v0813\
      3 v08223;v03212 v03458"

/-- The serialization and relabeling witnesses for row 007 from column 000. -/
noncomputable def Row007From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;v03262/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove17 v03508/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove33;v03197/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove18 v03443/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove34;v03197/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove20 v03443/EN.Certificate.ReplayGluingRows.Block093.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove36;v09624/EN.Certificate.ReplayGluingRows.Block0\
    93.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove66 v10226/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove98 v10635/EN.Certificate.ReplayGlu\
    ingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove139 v10884/EN.Certificate.R\
    eplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove172;v09673/EN.Certi\
    ficate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove67 v10254/E\
    N.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove99 v\
    10663/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
    ove139 v10898/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove172;v09685/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0000.maskMove66 v10264/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove98 v10691/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove139 v10910/EN.Certificate.ReplayGluingRows.Block093.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0001.maskMove173;v02754/EN.Certificate.ReplayGluingRows.Block093.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove13 v03080/EN.Certificate.ReplayGluingRows.Blo\
    ck093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove29;v06291/EN.Certificate.ReplayGluingR\
    ows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove85 v06543/EN.Certificate.Replay\
    GluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove115 v07854/EN.Certificat\
    e.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove159 v08054/EN.Ce\
    rtificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove192;v027\
    20/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    13 v03061/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove29;v06396/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove85 v06648/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove115 v07861/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove159 v08061/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove192;v02644/EN.Certificate.ReplayGluingRows.Block093.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove13 v03040/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove29;v06249/EN.Certificate.ReplayGluingRows.\
    Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove85 v06501/EN.Certificate.ReplayGlui\
    ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove115 v07835/EN.Certificate.Re\
    playGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove159 v08035/EN.Certif\
    icate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove192;v06326/E\
    N.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove85 v\
    06578/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove115 v07854/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove160 v08054/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0001.maskMove193;v09586/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove86 v10023/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove116 v09739/EN.Certificate.ReplayGluingRows.Block093.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove161 v10211/EN.Certificate.ReplayGluingRows.Block093.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove194;v09574/EN.Certificate.ReplayGluingRows.B\
    lock093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove86 v10009/EN.Certificate.ReplayGluin\
    gRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v09732/EN.Certificate.Rep\
    layGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove161 v10204/EN.Certifi\
    cate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove194;v09541/EN\
    .Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove86 v0\
    9988/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve116 v09713/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove161 v10185/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove194;v09593/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove86 v10016/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove116 v09725/EN.Certificate.ReplayGluingRows.Block093.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0001.maskMove162 v10197/EN.Certificate.ReplayGluingRows.Block093.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove195;v12538/EN.Certificate.ReplayGluingRows.Bl\
    ock093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove88 v12639/EN.Certificate.ReplayGluing\
    Rows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove117 v12991/EN.Certificate.Repl\
    ayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove163 v13350/EN.Certific\
    ate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove196;v12578/EN.\
    Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove90 v12\
    742/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
    e118 v12998/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001\
    .maskMove163 v13357/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove196;v12566/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove90 v12735/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove118 v12985/EN.Certificate.ReplayGluingRows.Block093.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove163 v13344/EN.Certificate.ReplayGluingRows.Block093.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove196;v12549/EN.Certificate.ReplayGluingRows.Blo\
    ck093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove90 v12703/EN.Certificate.ReplayGluingR\
    ows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove117 v12966/EN.Certificate.Repla\
    yGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove163 v13325/EN.Certifica\
    te.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove196;v12582/EN.C\
    ertificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove90 v127\
    28/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    117 v12991/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove164 v13350/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove197;v03257/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove18 v03503/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove34;v06735/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove93 v06935/EN.Certificate.ReplayGluingRows.Block093.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove120 v08127/EN.Certificate.ReplayGluingRows.Block0\
    93.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove167 v08217/EN.Certificate.ReplayGluingRow\
    s.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove200;v03269/EN.Certificate.ReplayG\
    luingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove17 v03515/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove33;v06805/EN.Certi\
    ficate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove93 v07005/E\
    N.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove120 \
    v08133/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move166 v08223/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove199;v03212/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove18 v03458/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove34"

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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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

end EN.Certificate.ReplayGluingRows.Block093.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block093.Rows008From000

open EN.Certificate.ReplayGluingRows.Block093
    EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 008 starting at column 000. -/
noncomputable def Row008From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;v03147 v03393;v03163 v03409;v09619 v10221 v10439 v10759;v09624 v10226 v10446 v10766;v0\
    9659 v10240 v10460 v10780;v02757 v02989;v06277 v06529 v07768 v07968;v02741 v03010;v06375 v0662\
    7 v07775 v07975;v02678 v02968;v06235 v06487 v07762 v07962;v06312 v06564 v07768 v07968;v09593 v\
    09974 v09685 v10157;v09581 v09960 v09699 v10171;v09553 v09953 v09692 v10164;v09586 v09967 v096\
    78 v10150;v12538 v12632 v12947 v13306;v12582 v12728 v12954 v13313;v12573 v12717 v12941 v13300;\
    v12559 v12696 v12935 v13294;v12578 v12724 v12947 v13306;v03186 v03432;v06722 v06922 v08094 v08\
    184;v03207 v03453;v06786 v06986 v08101 v08191;v03157 v03403"

/-- The serialization and relabeling witnesses for row 008 from column 000. -/
noncomputable def Row008From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;v03147/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    000.maskMove17 v03393/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0000.maskMove33;v03163/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove17 v03409/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove33;v09619/EN.Certificate.ReplayGluingRows.Block093.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove67 v10221/EN.Certificate.ReplayGluingRows.Block093.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove99 v10439/EN.Certificate.ReplayGluingRows.Block\
    093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove139 v10759/EN.Certificate.ReplayGluingRo\
    ws.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove172;v09624/EN.Certificate.Replay\
    GluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove67 v10226/EN.Certificate\
    .ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove99 v10446/EN.Cert\
    ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove139 v10766\
    /EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove17\
    2;v09659/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove67 v10240/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove101 v10460/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0001.maskMove139 v10780/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove172;v02757/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove14 v02989/EN.Certificate.ReplayGluingRows.Block093.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove30;v06277/EN.Certificate.ReplayGluingRows.Block093\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove85 v06529/EN.Certificate.ReplayGluingRows.B\
    lock093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove115 v07768/EN.Certificate.ReplayGlui\
    ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove159 v07968/EN.Certificate.Re\
    playGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove192;v02741/EN.Certif\
    icate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove13 v03010/EN\
    .Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove30;v0\
    6375/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve85 v06627/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove115 v07775/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove159 v07975/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove192;v02678/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove13 v02968/EN.Certificate.ReplayGluingRows.Block093.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove30;v06235/EN.Certificate.ReplayGluingRows.Block093.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove85 v06487/EN.Certificate.ReplayGluingRows.Block\
    093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove115 v07762/EN.Certificate.ReplayGluingRo\
    ws.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove159 v07962/EN.Certificate.Replay\
    GluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove192;v06312/EN.Certificat\
    e.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove85 v06564/EN.Cer\
    tificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove115 v0776\
    8/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove1\
    60 v07968/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove193;v09593/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove87 v09974/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove116 v09685/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove162 v10157/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove195;v09581/EN.Certificate.ReplayGluingRows.Block093.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove87 v09960/EN.Certificate.ReplayGluingRows.Block0\
    93.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v09699/EN.Certificate.ReplayGluingRow\
    s.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove162 v10171/EN.Certificate.ReplayG\
    luingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove195;v09553/EN.Certificate\
    .ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove86 v09953/EN.Cert\
    ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v09692\
    /EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove16\
    2 v10164/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove195;v09586/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove87 v09967/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove116 v09678/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove162 v10150/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove195;v12538/EN.Certificate.ReplayGluingRows.Block093.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove89 v12632/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove117 v12947/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove163 v13306/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove196;v12582/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove91 v12728/EN.Certi\
    ficate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove118 v12954/\
    EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove16\
    3 v13313/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove196;v12573/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove91 v12717/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove118 v12941/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove163 v13300/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove196;v12559/EN.Certificate.ReplayGluingRows.Block093.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove90 v12696/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove117 v12935/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove163 v13294/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove196;v12578/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove91 v12724/EN.Certi\
    ficate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove118 v12947/\
    EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove16\
    4 v13306/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove197;v03186/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove17 v03432/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove33;v06722/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove93 v06922/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0000.maskMove120 v08094/EN.Certificate.ReplayGluingRows.Block093.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove166 v08184/EN.Certificate.ReplayGluingRows.Block093\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove199;v03207/EN.Certificate.ReplayGluingRows.\
    Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove17 v03453/EN.Certificate.ReplayGlui\
    ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove33;v06786/EN.Certificate.Rep\
    layGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove93 v06986/EN.Certific\
    ate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove120 v08101/EN.\
    Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove166 v0\
    8191/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve199;v03157/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove17 v03403/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove33"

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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
    ";;;;;;;;;v03147 v03393;v09659 v10240 v10586 v10837;v09685 v10264 v10593 v10858;v09739 v10259 v\
    10607 v10844;v02610 v02909;v06270 v06522 v07736 v07936;v02589 v02888;v06354 v06606 v07743 v079\
    43;v02568 v02867;v06228 v06480 v07730 v07930;v06305 v06557 v07736 v07936;v09527 v09848 v09659 \
    v10105;v09520 v09834 v09645 v10091;v09513 v09827 v09638 v10084;v09527 v09841 v09652 v10098;v12\
    535 v12628 v12861 v13176;v12538 v12639 v12868 v13183;v12528 v12621 v12855 v13170;v12521 v1261\
    4 v12849 v13164;v12538 v12632 v12861 v13176;v03186 v03432;v06722 v06922 v08094 v08184;v03207 v\
    03453;v06786 v06986 v08101 v08191;v03170 v03416"

/-- The serialization and relabeling witnesses for row 009 from column 000. -/
noncomputable def Row009From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;v03147/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove19 v03393/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove35;v09659/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove66 v10240/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove100 v10586/EN.Certificate.ReplayGluingRows.Block093.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove139 v10837/EN.Certificate.ReplayGluingRows.Block093.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove173;v09685/EN.Certificate.ReplayGluingRows.B\
    lock093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove67 v10264/EN.Certificate.ReplayGluin\
    gRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove99 v10593/EN.Certificate.Repl\
    ayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove139 v10858/EN.Certific\
    ate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove173;v09739/EN.\
    Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove67 v10\
    259/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
    e103 v10607/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001\
    .maskMove139 v10844/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove173;v02610/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove13 v02909/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove29;v06270/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove85 v06522/EN.Certificate.ReplayGluingRows.Block093.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove115 v07736/EN.Certificate.ReplayGluingRows.Block\
    093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove159 v07936/EN.Certificate.ReplayGluingRo\
    ws.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove192;v02589/EN.Certificate.Replay\
    GluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove13 v02888/EN.Certificate\
    .ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove29;v06354/EN.Cert\
    ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove85 v06606/\
    EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove11\
    5 v07743/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove159 v07943/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove192;v02568/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove13 v02867/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove29;v06228/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove85 v06480/EN.Certificate.ReplayGluingRows.Block093.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove115 v07730/EN.Certificate.ReplayGluingRows.Block093\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove159 v07930/EN.Certificate.ReplayGluingRows.\
    Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove192;v06305/EN.Certificate.ReplayGlu\
    ingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove85 v06557/EN.Certificate.Re\
    playGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove115 v07736/EN.Certif\
    icate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove160 v07936/E\
    N.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove193;\
    v09527/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move86 v09848/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove116 v09659/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0001.maskMove161 v10105/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0001.maskMove194;v09520/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0000.maskMove86 v09834/EN.Certificate.ReplayGluingRows.Block093.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v09645/EN.Certificate.ReplayGluingRows.Block093.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove161 v10091/EN.Certificate.ReplayGluingRows.B\
    lock093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove194;v09513/EN.Certificate.ReplayGlui\
    ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove86 v09827/EN.Certificate.Rep\
    layGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v09638/EN.Certifi\
    cate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove161 v10084/EN\
    .Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove194;v\
    09527/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove87 v09841/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove116 v09652/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove161 v10098/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove194;v12535/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove91 v12628/EN.Certificate.ReplayGluingRows.Block093.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove118 v12861/EN.Certificate.ReplayGluingRows.Block093.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove163 v13176/EN.Certificate.ReplayGluingRows.Bl\
    ock093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove196;v12538/EN.Certificate.ReplayGluin\
    gRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove90 v12639/EN.Certificate.Repl\
    ayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove118 v12868/EN.Certific\
    ate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove163 v13183/EN.\
    Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove196;v1\
    2528/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve90 v12621/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove118 v12855/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove163 v13170/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove196;v12521/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove90 v12614/EN.Certificate.ReplayGluingRows.Block093.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove118 v12849/EN.Certificate.ReplayGluingRows.Block093.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove163 v13164/EN.Certificate.ReplayGluingRows.Blo\
    ck093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove196;v12538/EN.Certificate.ReplayGluing\
    Rows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove91 v12632/EN.Certificate.Repla\
    yGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove118 v12861/EN.Certifica\
    te.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove164 v13176/EN.C\
    ertificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove197;v03\
    186/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
    e19 v03432/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove35;v06722/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove94 v06922/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove121 v08094/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove168 v08184/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove201;v03207/EN.Certificate.ReplayGluingRows.Block093.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove19 v03453/EN.Certificate.ReplayGluingRows.Block0\
    93.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove35;v06786/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove94 v06986/EN.Certificate.ReplayGlu\
    ingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove121 v08101/EN.Certificate.R\
    eplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove168 v08191/EN.Certi\
    ficate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove201;v03170/\
    EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove19 \
    v03416/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move35"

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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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

end EN.Certificate.ReplayGluingRows.Block093.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block093.Rows008From000

open EN.Certificate.ReplayGluingRows.Block093
    EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 010 starting at column 000. -/
noncomputable def Row010From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;v18253 v18679 v19144 v19661 v19144 v19661 v20858 v20996 v25696 v25921 v26218 v26906 \
    v26218 v26906 v30367 v30828;v18254 v18680 v19145 v19662 v19155 v19673 v20859 v20997 v25697 v25\
    922 v26217 v26907 v26238 v26919 v30368 v30829;v18260 v18687 v19151 v19669 v19159 v19678 v2086\
    3 v21002 v25702 v25928 v26224 v26914 v26242 v26923 v30372 v30834;v09531 v09663 v10325 v10592;v\
    18615 v18652 v20139 v20178 v18718 v18765 v20480 v20528 v27293 v27319 v29102 v29168 v27315 v273\
    58 v29378 v29456;v09517 v09642 v10372 v10655;v18626 v18667 v20140 v20179 v18729 v18780 v20490 \
    v20538 v27298 v27327 v29114 v29180 v27333 v27369 v29390 v29468;v09531 v09656 v10325 v10550;v18\
    615 v18645 v20138 v20177 v18718 v18758 v20473 v20521 v27293 v27313 v29094 v29160 v27315 v2735\
    0 v29370 v29448;v18621 v18658 v20139 v20178 v18724 v18771 v20480 v20528 v27292 v27312 v29085 v\
    29151 v27321 v27356 v29361 v29439;v27402 v27472 v27426 v27563 v28461 v28692 v32620 v32752 v284\
    51 v29705 v28506 v29771 v37042 v37102 v37066 v37155;v27399 v27469 v27423 v27560 v28459 v28690 \
    v32616 v32748 v28460 v29706 v28515 v29772 v37039 v37106 v37070 v37159;v27402 v27473 v27427 v27\
    564 v28451 v28682 v32607 v32739 v28461 v29708 v28516 v29774 v37042 v37104 v37068 v37157;v2740\
    1 v27471 v27425 v27562 v28444 v28675 v32590 v32722 v28444 v29703 v28499 v29769 v37040 v37100 v\
    37064 v37153;v28259 v28316 v31315 v31656 v28537 v28780 v32856 v32972 v37209 v37273 v38879 v389\
    79 v37265 v37410 v39461 v39643;v28264 v28350 v31317 v31658 v28571 v28824 v32883 v32999 v37211 \
    v37294 v38882 v39003 v37300 v37428 v39485 v39667;v28258 v28348 v31311 v31651 v28569 v28822 v32\
    880 v32996 v37207 v37290 v38877 v38998 v37296 v37424 v39480 v39662;v28261 v28340 v31316 v3165\
    7 v28561 v28814 v32872 v32988 v37210 v37281 v38880 v38988 v37282 v37417 v39470 v39652;v28260 v\
    28333 v31315 v31656 v28554 v28807 v32856 v32972 v37208 v37264 v38878 v38969 v37274 v37409 v394\
    40 v39622;v09656 v10244 v10550 v10843;v18645 v18691 v20419 v20446 v18758 v18811 v20576 v20634 \
    v27313 v27355 v29234 v29312 v27350 v27385 v29534 v29625;v09628 v10230 v10641 v10890;v18665 v18\
    702 v20420 v20447 v18778 v18822 v20586 v20644 v27325 v27363 v29246 v29324 v27366 v27390 v2954\
    6 v29637;v09622 v10224 v10445 v10765"

/-- Consecutive entries of Row010From000Witnesses, part 0. -/
noncomputable def Row010From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;v18253/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves\
    .Par\
    t0001.maskMove215 v18679/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove239 v19144/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove259 v19661/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove281 v19144/EN.Certificate.ReplayGluingRows.Block093.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove302 v19661/EN.Certificate.ReplayGluingRows.Block\
    093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove323 v20858/EN.Certificate.ReplayGluingRo\
    ws.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove344 v20996/EN.Certificate.Replay\
    GluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove381 v25696/EN.Certificat\
    e.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove418 v25921/EN.Ce\
    rtificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove448 v262\
    18/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    471 v26906/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove491 v26218/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove510 v26906/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove534 v30367/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove559 v30828/EN.Certificate.ReplayGluingRows.Block093.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove593;v18254/EN.Certificate.ReplayGluingRows.Block093.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove215 v18680/EN.Certificate.ReplayGluingRows.Blo\
    ck093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove239 v19145/EN.Certificate.ReplayGluing\
    Rows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove259 v19662/EN.Certificate.Repl\
    ayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v19155/EN.Certific\
    ate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove302 v19673/EN.\
    Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove323 v2\
    0859/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve345 v20997/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove382 v25697/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove418 v25922/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove448 v26217/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove471 v26907/EN.Certificate.ReplayGluingRows.Block093.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove491 v26238/EN.Certificate.ReplayGluingRows.Block093.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove510 v26919/EN.Certificate.ReplayGluingRows.B\
    lock093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove534 v30368/EN.Certificate.ReplayGlui\
    ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove560 v30829/EN.Certificate.Re\
    playGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove594;v18260/EN.Certif\
    icate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove215 v18687/E\
    N.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove239 \
    v19151/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move259 v19669/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove281 v19159/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove302 v19678/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove323 v20863/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove345 v21002/EN.Certificate.ReplayGluingRows.Block093.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v25702/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove418 v25928/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove448 v26224/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove471 v26914/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove491 v26242/EN.Cert\
    ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove510 v26923\
    /EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove53\
    4 v30372/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove560 v30834/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove594;v09531/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove37 v09663/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove51 v10325/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove122 v10592/EN.Certificate.ReplayGluingRows.Block093.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove202;v18615/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove217 v18652/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v20139/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove260 v20178/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove282 v18718/EN.Cert\
    ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove303 v18765\
    /EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove32\
    4 v20480/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove347 v20528/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove384 v27293/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove420 v27319/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove450 v29102/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove472 v29168/EN.Certificate.ReplayGluingRows.Block093.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove492 v27315/EN.Certificate.ReplayGluingRows.Block\
    093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove511 v27358/EN.Certificate.ReplayGluingRo\
    ws.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove535 v29378/EN.Certificate.Replay\
    GluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove562 v29456/EN.Certificat\
    e.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove596;v09517/EN.Ce\
    rtificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove37 v0964\
    2/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove5\
    1 v10372/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove122 v10655/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove202;v18626/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove217 v18667/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove241 v20140/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove260 v20179/EN.Certificate.ReplayGluingRows.Block093.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove282 v18729/EN.Certificate.ReplayGluingRows.Block\
    093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove303 v18780/EN.Certificate.ReplayGluingRo\
    ws.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove324 v20490/EN.Certificate.Replay\
    GluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove347 v20538/EN.Certificat\
    e.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove384 v27298/EN.Ce\
    rtificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove422 v273\
    27/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    450 v29114/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove472 v29180/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove492 v27333/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove511 v27369/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove536 v29390/EN.Certificate.ReplayGluingRows.Block093.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove562 v29468/EN.Certificate.ReplayGluingRows.Block093.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove596;v09531/EN.Certificate.ReplayGluingRows.Blo\
    ck093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove38 v09656/EN.Certificate.ReplayGluingR\
    ows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove51 v10325/EN.Certificate.Replay\
    GluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove123 v10550/EN.Certificat\
    e.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove202;v18615/EN.Ce\
    rtificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove218 v186\
    45/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    241 v20138/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove260 v20177/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove282 v18718/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove304 v18758/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove324 v20473/EN.Certificate.ReplayGluingRows.Block093.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove347 v20521/EN.Certificate.ReplayGluingRows.Block093.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove384 v27293/EN.Certificate.ReplayGluingRows.Blo\
    ck093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove425 v27313/EN.Certificate.ReplayGluing\
    Rows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove451 v29094/EN.Certificate.Repl\
    ayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove472 v29160/EN.Certific\
    ate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove492 v27315/EN.\
    Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove512 v2\
    7350/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve536 v29370/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove562 v29448/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove596;v18621/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove217 v18658/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove241 v20139/EN.Certificate.ReplayGluingRows.Block093.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove261 v20178/EN.Certificate.ReplayGluingRows.Block093.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove283 v18724/EN.Certificate.ReplayGluingRows.B\
    lock093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove303 v18771/EN.Certificate.ReplayGlui\
    ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove324 v20480/EN.Certificate.Re\
    playGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove348 v20528/EN.Certif\
    icate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove385 v27292/E\
    N.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove422 \
    v27312/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move450 v29085/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove472 v29151/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove492 v27321/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove511 v27356/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove536 v29361/EN.Certificate.ReplayGluingRows.Block093.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove562 v29439/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove596;v27402/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove220 v27472/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v27426/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v27563/EN.Cert\
    ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove284 v28461\
    /EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove30\
    5 v28692/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove325 v32620/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove349 v32752/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove386 v28451/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove426 v29705/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove452 v28506/EN.Certificate.ReplayGluingRows.Block093.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove473 v29771/EN.Certificate.ReplayGluingRows.Block\
    093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove493 v37042/EN.Certificate.ReplayGluingRo\
    ws.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove516 v37102/EN.Certificate.Replay\
    GluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove538 v37066/EN.Certificat\
    e.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove564 v37155/EN.Ce\
    rtificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove597;v273\
    99/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    219 v27469/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove242 v27423/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove262 v27560/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove284 v28459/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove305 v28690/EN.Certificate.ReplayGluingRows.Block093.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove325 v32616/EN.Certificate.ReplayGluingRows.Block093.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove349 v32748/EN.Certificate.ReplayGluingRows.Blo\
    ck093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove386 v28460/EN.Certificate.ReplayGluing\
    Rows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove426 v29706/EN.Certificate.Repl\
    ayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove452 v28515/EN.Certific\
    ate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove473 v29772/EN.\
    Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove493 v3\
    7039/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve513 v37106/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove538 v37070/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove564 v37159/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove597;v27402/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove219 v27473/EN.Certificate.ReplayGluingRows.Block093.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v27427/EN.Certificate.ReplayGluingRows.Block093.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v27564/EN.Certificate.ReplayGluingRows.B\
    lock093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove284 v28451/EN.Certificate.ReplayGlui\
    ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove305 v28682/EN.Certificate.Re\
    playGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v32607/EN.Certif\
    icate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove349 v32739/E\
    N.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove386 \
    v28461/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move426 v29708/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove452 v28516/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove473 v29774/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove493 v37042/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove513 v37104/EN.Certificate.ReplayGluingRows.Block093.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove538 v37068/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove564 v37157/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove597"

/-- Consecutive entries of Row010From000Witnesses, part 1. -/
noncomputable def Row010From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v27401/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove220 v27471/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v27425/EN.Cert\
    ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v27562\
    /EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove28\
    4 v28444/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove305 v28675/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove325 v32590/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove349 v32722/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove386 v28444/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove426 v29703/EN.Certificate.ReplayGluingRows.Block093.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove452 v28499/EN.Certificate.ReplayGluingRows.Block\
    093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove473 v29769/EN.Certificate.ReplayGluingRo\
    ws.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove493 v37040/EN.Certificate.Replay\
    GluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove514 v37100/EN.Certificat\
    e.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove537 v37064/EN.Ce\
    rtificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove564 v371\
    53/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    597;v28259/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove222 v28316/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove243 v31315/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove264 v31656/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove285 v28537/EN.Certificate.ReplayGluingRows.Block093.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove306 v28780/EN.Certificate.ReplayGluingRows.Block093.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v32856/EN.Certificate.ReplayGluingRows.Blo\
    ck093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove350 v32972/EN.Certificate.ReplayGluing\
    Rows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove387 v37209/EN.Certificate.Repl\
    ayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v37273/EN.Certific\
    ate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v38879/EN.\
    Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove474 v3\
    8979/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve494 v37265/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove517 v37410/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove539 v39461/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove565 v39643/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove598;v28264/EN.Certificate.ReplayGluingRows.Block093.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove222 v28350/EN.Certificate.ReplayGluingRows.Block093.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v31317/EN.Certificate.ReplayGluingRows.B\
    lock093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove264 v31658/EN.Certificate.ReplayGlui\
    ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove285 v28571/EN.Certificate.Re\
    playGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove306 v28824/EN.Certif\
    icate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v32883/E\
    N.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove350 \
    v32999/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move387 v37211/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove429 v37294/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove453 v38882/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove474 v39003/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove494 v37300/EN.Certificate.ReplayGluingRows.Block093.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove517 v37428/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove540 v39485/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove565 v39667/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove598;v28258/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove222 v28348/EN.Cert\
    ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v31311\
    /EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove26\
    4 v31651/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove285 v28569/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove306 v28822/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove326 v32880/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove350 v32996/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove387 v37207/EN.Certificate.ReplayGluingRows.Block093.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v37290/EN.Certificate.ReplayGluingRows.Block\
    093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v38877/EN.Certificate.ReplayGluingRo\
    ws.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove474 v38998/EN.Certificate.Replay\
    GluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove494 v37296/EN.Certificat\
    e.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove517 v37424/EN.Ce\
    rtificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove540 v394\
    80/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    565 v39662/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove598;v28261/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove222 v28340/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove243 v31316/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove264 v31657/EN.Certificate.ReplayGluingRows.Block093.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove285 v28561/EN.Certificate.ReplayGluingRows.Block093.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove306 v28814/EN.Certificate.ReplayGluingRows.Blo\
    ck093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v32872/EN.Certificate.ReplayGluing\
    Rows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove350 v32988/EN.Certificate.Repl\
    ayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove387 v37210/EN.Certific\
    ate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v37281/EN.\
    Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v3\
    8880/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve474 v38988/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove494 v37282/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove517 v37417/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove540 v39470/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove565 v39652/EN.Certificate.ReplayGluingRows.Block093.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove598;v28260/EN.Certificate.ReplayGluingRows.Block093.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove222 v28333/EN.Certificate.ReplayGluingRows.B\
    lock093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v31315/EN.Certificate.ReplayGlui\
    ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove265 v31656/EN.Certificate.Re\
    playGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove286 v28554/EN.Certif\
    icate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove306 v28807/E\
    N.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 \
    v32856/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move351 v32972/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove388 v37208/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove429 v37264/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove453 v38878/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove474 v38969/EN.Certificate.ReplayGluingRows.Block093.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove494 v37274/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove517 v37409/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove540 v39440/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove565 v39622/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove598;v09656/EN.Cert\
    ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove39 v10244/\
    EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove53 \
    v10550/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move124 v10843/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove203;v18645/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove223 v18691/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove244 v20419/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove266 v20446/EN.Certificate.ReplayGluingRows.Block093.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove287 v18758/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove307 v18811/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove327 v20576/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove352 v20634/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v27313/EN.Cert\
    ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove431 v27355\
    /EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove45\
    4 v29234/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove476 v29312/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove495 v27350/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove518 v27385/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove541 v29534/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove566 v29625/EN.Certificate.ReplayGluingRows.Block093.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove599;v09628/EN.Certificate.ReplayGluingRows.Block\
    093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove39 v10230/EN.Certificate.ReplayGluingRow\
    s.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove53 v10641/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove124 v10890/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove203;v18665/EN.Cert\
    ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove223 v18702\
    /EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove24\
    4 v20420/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove266 v20447/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove287 v18778/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove307 v18822/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove327 v20586/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove352 v20644/EN.Certificate.ReplayGluingRows.Block093.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v27325/EN.Certificate.ReplayGluingRows.Block\
    093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove432 v27363/EN.Certificate.ReplayGluingRo\
    ws.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove454 v29246/EN.Certificate.Replay\
    GluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove476 v29324/EN.Certificat\
    e.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove495 v27366/EN.Ce\
    rtificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove518 v273\
    90/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    543 v29546/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove566 v29637/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove599;v09622/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove39 v10224/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove53 v10445/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove124 v10765/EN.Certificate.ReplayGluingRows.Block093.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove203"

/-- The serialization and relabeling witnesses for row 010 from column 000. -/
noncomputable def Row010From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  Row010From000WitnessesChunk0 ++ Row010From000WitnessesChunk1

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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
    ";;;;;;;;;;;v18262 v18689 v19163 v19682 v19163 v19682 v20866 v21005 v25706 v25932 v26229 v2692\
    9 v26229 v26929 v30376 v30838;v18265 v18693 v19175 v19696 v19167 v19687 v20869 v21009 v25708 v\
    25935 v26251 v26944 v26233 v26933 v30379 v30842;v09590 v09742 v10332 v10613;v18616 v18655 v201\
    62 v20201 v18719 v18768 v20484 v20532 v27292 v27321 v29106 v29172 v27312 v27356 v29382 v29460;\
    v09545 v09717 v10386 v10718;v18628 v18676 v20164 v20203 v18731 v18789 v20500 v20548 v27298 v27\
    333 v29132 v29198 v27327 v27369 v29408 v29486;v09597 v09730 v10346 v10571;v18618 v18648 v2015\
    8 v20197 v18721 v18761 v20476 v20524 v27293 v27315 v29098 v29164 v27313 v27350 v29374 v29452;v\
    18622 v18661 v20162 v20201 v18725 v18774 v20484 v20532 v27293 v27315 v29089 v29155 v27319 v273\
    58 v29365 v29443;v27414 v27502 v27441 v27602 v28466 v28697 v32626 v32758 v28456 v29746 v28511 \
    v29812 v37048 v37124 v37081 v37193;v27404 v27496 v27436 v27596 v28464 v28695 v32622 v32754 v28\
    474 v29749 v28529 v29815 v37044 v37122 v37086 v37203;v27413 v27503 v27442 v27603 v28452 v2868\
    3 v32608 v32740 v28476 v29752 v28531 v29818 v37046 v37116 v37088 v37200;v27412 v27501 v27438 v\
    27601 v28445 v28676 v32591 v32723 v28449 v29737 v28504 v29803 v37041 v37101 v37067 v37182;v282\
    60 v28317 v31328 v31671 v28538 v28781 v32857 v32973 v37208 v37274 v38888 v38980 v37264 v37409 \
    v39462 v39644;v28271 v28355 v31330 v31673 v28576 v28829 v32888 v33004 v37211 v37300 v38891 v39\
    010 v37294 v37428 v39492 v39674;v28266 v28353 v31319 v31660 v28574 v28827 v32885 v33001 v3720\
    7 v37296 v38887 v39005 v37290 v37424 v39487 v39669;v28268 v28341 v31329 v31672 v28562 v28815 v\
    32873 v32989 v37210 v37282 v38889 v38989 v37281 v37417 v39471 v39653;v28267 v28334 v31328 v316\
    71 v28555 v28808 v32857 v32973 v37209 v37265 v38879 v38970 v37273 v37410 v39441 v39623;v09683 \
    v10263 v10557 v10850;v18646 v18692 v20432 v20459 v18759 v18812 v20580 v20638 v27312 v27356 v29\
    238 v29316 v27349 v27384 v29538 v29629;v09676 v10257 v10669 v10904;v18669 v18704 v20435 v2046\
    2 v18782 v18824 v20596 v20654 v27325 v27366 v29264 v29342 v27363 v27390 v29564 v29655;v09629 v\
    10231 v10452 v10772"

/-- Consecutive entries of Row011From000Witnesses, part 0. -/
noncomputable def Row011From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;v18262/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMove\
    s.Pa\
    rt0001.maskMove215 v18689/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0001.maskMove239 v19163/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0002.maskMove259 v19682/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0002.maskMove281 v19163/EN.Certificate.ReplayGluingRows.Block093.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0002.maskMove302 v19682/EN.Certificate.ReplayGluingRows.Bloc\
    k093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove323 v20866/EN.Certificate.ReplayGluingR\
    ows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove344 v21005/EN.Certificate.Repla\
    yGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove381 v25706/EN.Certifica\
    te.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove418 v25932/EN.C\
    ertificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove448 v26\
    229/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMov\
    e471 v26929/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003\
    .maskMove491 v26229/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0003.maskMove510 v26929/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0004.maskMove534 v30376/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0004.maskMove559 v30838/EN.Certificate.ReplayGluingRows.Block093.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0004.maskMove593;v18265/EN.Certificate.ReplayGluingRows.Block093.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove216 v18693/EN.Certificate.ReplayGluingRows.Bl\
    ock093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove240 v19175/EN.Certificate.ReplayGluin\
    gRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove259 v19696/EN.Certificate.Rep\
    layGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v19167/EN.Certifi\
    cate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove302 v19687/EN\
    .Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove323 v\
    20869/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskM\
    ove346 v21009/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    02.maskMove383 v25708/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0003.maskMove419 v25935/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0003.maskMove449 v26251/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0003.maskMove471 v26944/EN.Certificate.ReplayGluingRows.Block093.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0003.maskMove491 v26233/EN.Certificate.ReplayGluingRows.Block093\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove510 v26933/EN.Certificate.ReplayGluingRows.\
    Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove534 v30379/EN.Certificate.ReplayGlu\
    ingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove561 v30842/EN.Certificate.R\
    eplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove595;v09590/EN.Certi\
    ficate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove37 v09742/E\
    N.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove51 v\
    10332/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove122 v10613/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove202;v18616/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0001.maskMove217 v18655/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0001.maskMove241 v20162/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0002.maskMove260 v20201/EN.Certificate.ReplayGluingRows.Block093.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0002.maskMove282 v18719/EN.Certificate.ReplayGluingRows.Block093\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove303 v18768/EN.Certificate.ReplayGluingRows.\
    Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove324 v20484/EN.Certificate.ReplayGlu\
    ingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove347 v20532/EN.Certificate.R\
    eplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove384 v27292/EN.Certi\
    ficate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove420 v27321/\
    EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove45\
    0 v29106/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove472 v29172/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove492 v27312/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove511 v27356/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove535 v29382/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove562 v29460/EN.Certificate.ReplayGluingRows.Block093.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove596;v09545/EN.Certificate.ReplayGluingRows.Block\
    093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove37 v09717/EN.Certificate.ReplayGluingRow\
    s.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove51 v10386/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove122 v10718/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove202;v18628/EN.Cert\
    ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove217 v18676\
    /EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove24\
    1 v20164/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove260 v20203/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove282 v18731/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove303 v18789/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove324 v20500/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove347 v20548/EN.Certificate.ReplayGluingRows.Block093.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove384 v27298/EN.Certificate.ReplayGluingRows.Block\
    093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove420 v27333/EN.Certificate.ReplayGluingRo\
    ws.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove450 v29132/EN.Certificate.Replay\
    GluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove472 v29198/EN.Certificat\
    e.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove492 v27327/EN.Ce\
    rtificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove511 v273\
    69/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    535 v29408/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove562 v29486/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove596;v09597/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove37 v09730/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove52 v10346/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove123 v10571/EN.Certificate.ReplayGluingRows.Block093.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove202;v18618/EN.Certificate.ReplayGluingRows.Block\
    093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove218 v18648/EN.Certificate.ReplayGluingRo\
    ws.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v20158/EN.Certificate.Replay\
    GluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove260 v20197/EN.Certificat\
    e.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove282 v18721/EN.Ce\
    rtificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove304 v187\
    61/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    324 v20476/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove347 v20524/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove384 v27293/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove423 v27315/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove451 v29098/EN.Certificate.ReplayGluingRows.Block093.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove472 v29164/EN.Certificate.ReplayGluingRows.Block093.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove492 v27313/EN.Certificate.ReplayGluingRows.Blo\
    ck093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove512 v27350/EN.Certificate.ReplayGluing\
    Rows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove535 v29374/EN.Certificate.Repl\
    ayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove562 v29452/EN.Certific\
    ate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove596;v18622/EN.\
    Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove217 v1\
    8661/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve241 v20162/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove261 v20201/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove283 v18725/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove303 v18774/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove324 v20484/EN.Certificate.ReplayGluingRows.Block093.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove348 v20532/EN.Certificate.ReplayGluingRows.Block093.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove385 v27293/EN.Certificate.ReplayGluingRows.B\
    lock093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove422 v27315/EN.Certificate.ReplayGlui\
    ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove450 v29089/EN.Certificate.Re\
    playGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove472 v29155/EN.Certif\
    icate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove492 v27319/E\
    N.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove511 \
    v27358/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move536 v29365/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove562 v29443/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove596;v27414/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove219 v27502/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove242 v27441/EN.Certificate.ReplayGluingRows.Block093.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v27602/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove284 v28466/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove305 v28697/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v32626/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove349 v32758/EN.Cert\
    ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove386 v28456\
    /EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove42\
    6 v29746/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove452 v28511/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove473 v29812/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove493 v37048/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove513 v37124/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove537 v37081/EN.Certificate.ReplayGluingRows.Block093.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove563 v37193/EN.Certificate.ReplayGluingRows.Block\
    093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove597;v27404/EN.Certificate.ReplayGluingRo\
    ws.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove219 v27496/EN.Certificate.Replay\
    GluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v27436/EN.Certificat\
    e.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v27596/EN.Ce\
    rtificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove284 v284\
    64/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    305 v28695/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove325 v32622/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove349 v32754/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove386 v28474/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove426 v29749/EN.Certificate.ReplayGluingRows.Block093.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove452 v28529/EN.Certificate.ReplayGluingRows.Block093.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove473 v29815/EN.Certificate.ReplayGluingRows.Blo\
    ck093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove493 v37044/EN.Certificate.ReplayGluing\
    Rows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove513 v37122/EN.Certificate.Repl\
    ayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove537 v37086/EN.Certific\
    ate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove563 v37203/EN.\
    Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove597;v2\
    7413/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve219 v27503/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove242 v27442/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove262 v27603/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove284 v28452/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove305 v28683/EN.Certificate.ReplayGluingRows.Block093.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v32608/EN.Certificate.ReplayGluingRows.Block093.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove349 v32740/EN.Certificate.ReplayGluingRows.B\
    lock093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove386 v28476/EN.Certificate.ReplayGlui\
    ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove426 v29752/EN.Certificate.Re\
    playGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove452 v28531/EN.Certif\
    icate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove473 v29818/E\
    N.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove493 \
    v37046/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move513 v37116/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove537 v37088/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove563 v37200/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove597;v27412/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove219 v27501/EN.Certificate.ReplayGluingRows.Block093.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v27438/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove263 v27601/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove284 v28445/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove305 v28676/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v32591/EN.Cert\
    ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove349 v32723\
    /EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove38\
    6 v28449/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove426 v29737/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove452 v28504/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove473 v29803/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove493 v37041/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove514 v37101/EN.Certificate.ReplayGluingRows.Block093.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove537 v37067/EN.Certificate.ReplayGluingRows.Block\
    093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove563 v37182/EN.Certificate.ReplayGluingRo\
    ws.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove597"

/-- Consecutive entries of Row011From000Witnesses, part 1. -/
noncomputable def Row011From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v28260/EN.Certificate.Replay\
    GluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove221 v28317/EN.Certificat\
    e.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v31328/EN.Ce\
    rtificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove264 v316\
    71/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    285 v28538/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove306 v28781/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove326 v32857/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove350 v32973/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove387 v37208/EN.Certificate.ReplayGluingRows.Block093.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove427 v37274/EN.Certificate.ReplayGluingRows.Block093.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v38888/EN.Certificate.ReplayGluingRows.Blo\
    ck093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove474 v38980/EN.Certificate.ReplayGluing\
    Rows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove494 v37264/EN.Certificate.Repl\
    ayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove517 v37409/EN.Certific\
    ate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove539 v39462/EN.\
    Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove565 v3\
    9644/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve598;v28271/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove222 v28355/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove243 v31330/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove264 v31673/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove285 v28576/EN.Certificate.ReplayGluingRows.Block093.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove306 v28829/EN.Certificate.ReplayGluingRows.Block093.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v32888/EN.Certificate.ReplayGluingRows.B\
    lock093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove350 v33004/EN.Certificate.ReplayGlui\
    ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove387 v37211/EN.Certificate.Re\
    playGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove427 v37300/EN.Certif\
    icate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v38891/E\
    N.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove474 \
    v39010/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move494 v37294/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove517 v37428/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove539 v39492/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove565 v39674/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove598;v28266/EN.Certificate.ReplayGluingRows.Block093.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove222 v28353/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v31319/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove264 v31660/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove285 v28574/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove306 v28827/EN.Cert\
    ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v32885\
    /EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove35\
    0 v33001/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove387 v37207/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove427 v37296/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove453 v38887/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove474 v39005/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove494 v37290/EN.Certificate.ReplayGluingRows.Block093.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove517 v37424/EN.Certificate.ReplayGluingRows.Block\
    093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove539 v39487/EN.Certificate.ReplayGluingRo\
    ws.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove565 v39669/EN.Certificate.Replay\
    GluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove598;v28268/EN.Certificat\
    e.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove222 v28341/EN.Ce\
    rtificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v313\
    29/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    264 v31672/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove285 v28562/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove306 v28815/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove326 v32873/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove350 v32989/EN.Certificate.ReplayGluingRows.Block093.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove387 v37210/EN.Certificate.ReplayGluingRows.Block093.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove427 v37282/EN.Certificate.ReplayGluingRows.Blo\
    ck093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v38889/EN.Certificate.ReplayGluing\
    Rows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove474 v38989/EN.Certificate.Repl\
    ayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove494 v37281/EN.Certific\
    ate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove517 v37417/EN.\
    Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove539 v3\
    9471/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve565 v39653/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove598;v28267/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove222 v28334/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove243 v31328/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove265 v31671/EN.Certificate.ReplayGluingRows.Block093.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove286 v28555/EN.Certificate.ReplayGluingRows.Block093.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove306 v28808/EN.Certificate.ReplayGluingRows.B\
    lock093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v32857/EN.Certificate.ReplayGlui\
    ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove351 v32973/EN.Certificate.Re\
    playGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove388 v37209/EN.Certif\
    icate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove427 v37265/E\
    N.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453 \
    v38879/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move475 v38970/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove494 v37273/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove517 v37410/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove540 v39441/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove565 v39623/EN.Certificate.ReplayGluingRows.Block093.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove598;v09683/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove40 v10263/EN.Certificate.ReplayGluingRows.\
    Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove54 v10557/EN.Certificate.ReplayGlui\
    ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove124 v10850/EN.Certificate.Re\
    playGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove203;v18646/EN.Certif\
    icate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove223 v18692/E\
    N.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove244 \
    v20432/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move267 v20459/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove288 v18759/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove307 v18812/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove327 v20580/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove352 v20638/EN.Certificate.ReplayGluingRows.Block093.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v27312/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove431 v27356/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove454 v29238/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove476 v29316/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove495 v27349/EN.Cert\
    ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove518 v27384\
    /EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove54\
    1 v29538/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove566 v29629/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove599;v09676/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove39 v10257/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove53 v10669/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove124 v10904/EN.Certificate.ReplayGluingRows.Block093.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove203;v18669/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove223 v18704/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove244 v20435/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove266 v20462/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove287 v18782/EN.Cert\
    ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove307 v18824\
    /EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove32\
    7 v20596/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove352 v20654/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove389 v27325/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove431 v27366/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove454 v29264/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove476 v29342/EN.Certificate.ReplayGluingRows.Block093.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove495 v27363/EN.Certificate.ReplayGluingRows.Block\
    093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove518 v27390/EN.Certificate.ReplayGluingRo\
    ws.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove541 v29564/EN.Certificate.Replay\
    GluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove566 v29655/EN.Certificat\
    e.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove599;v09629/EN.Ce\
    rtificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove40 v1023\
    1/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove5\
    4 v10452/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove124 v10772/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove203"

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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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

end EN.Certificate.ReplayGluingRows.Block093.Rows008From000
end
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block093 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block093



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block093.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block093.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The serialized patterns and relabeling witnesses for the flag-pair cells. -/
def gluingRows : Array (Array (List PatternKey × List (ℕ × ReplayPermutation))) := #[
  EN.Certificate.ReplayGluingRows.Block093.Rows000From000.Row000From000,
  EN.Certificate.ReplayGluingRows.Block093.Rows000From000.Row001From000,
  EN.Certificate.ReplayGluingRows.Block093.Rows000From000.Row002From000,
  EN.Certificate.ReplayGluingRows.Block093.Rows000From000.Row003From000,
  EN.Certificate.ReplayGluingRows.Block093.Rows000From000.Row004From000,
  EN.Certificate.ReplayGluingRows.Block093.Rows000From000.Row005From000,
  EN.Certificate.ReplayGluingRows.Block093.Rows000From000.Row006From000,
  EN.Certificate.ReplayGluingRows.Block093.Rows000From000.Row007From000,
  EN.Certificate.ReplayGluingRows.Block093.Rows008From000.Row008From000,
  EN.Certificate.ReplayGluingRows.Block093.Rows008From000.Row009From000,
  EN.Certificate.ReplayGluingRows.Block093.Rows008From000.Row010From000,
  EN.Certificate.ReplayGluingRows.Block093.Rows008From000.Row011From000,
  EN.Certificate.ReplayGluingRows.Block093.Rows008From000.Row012From000,
  EN.Certificate.ReplayGluingRows.Block093.Rows008From000.Row013From000,
  EN.Certificate.ReplayGluingRows.Block093.Rows008From000.Row014From000,
  EN.Certificate.ReplayGluingRows.Block093.Rows008From000.Row015From000,
  EN.Certificate.ReplayGluingRows.Block093.Rows016From000.Row016From000,
  EN.Certificate.ReplayGluingRows.Block093.Rows016From000.Row017From000,
  EN.Certificate.ReplayGluingRows.Block093.Rows016From000.Row018From000,
  EN.Certificate.ReplayGluingRows.Block093.Rows016From000.Row019From000,
  EN.Certificate.ReplayGluingRows.Block093.Rows016From000.Row020From000,
  EN.Certificate.ReplayGluingRows.Block093.Rows016From000.Row021From000,
  EN.Certificate.ReplayGluingRows.Block093.Rows016From000.Row022From000,
  EN.Certificate.ReplayGluingRows.Block093.Rows016From000.Row023From000,
  EN.Certificate.ReplayGluingRows.Block093.Rows024From000.Row024From000,
  EN.Certificate.ReplayGluingRows.Block093.Rows024From000.Row025From000,
  EN.Certificate.ReplayGluingRows.Block093.Rows024From000.Row026From000,
  EN.Certificate.ReplayGluingRows.Block093.Rows024From000.Row027From000,
  EN.Certificate.ReplayGluingRows.Block093.Rows024From000.Row028From000,
  EN.Certificate.ReplayGluingRows.Block093.Rows024From000.Row029From000,
  EN.Certificate.ReplayGluingRows.Block093.Rows024From000.Row030From000,
  EN.Certificate.ReplayGluingRows.Block093.Rows024From000.Row031From000,
  EN.Certificate.ReplayGluingRows.Block093.Rows032From000.Row032From000,
  EN.Certificate.ReplayGluingRows.Block093.Rows032From000.Row033From000
]

/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
  (((gluingRows[i.val]?.getD #[])[j.val]?.getD ([], [])).1)

theorem cellsOK (i j : Fin block.flags.size) (hupper : i ≤ j) :
    ∃ F G, decodeFlag root block.flags[i.val] = some F ∧
      decodeFlag root block.flags[j.val] = some G ∧
      RootedFlag.replayGluing F G = some (keys i j) := by
  fin_cases i
  · exact EN.Certificate.ReplayGluingRows.Block093.Rows000From000.Row000From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block093.Rows000From000.Row001From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block093.Rows000From000.Row002From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block093.Rows000From000.Row003From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block093.Rows000From000.Row004From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block093.Rows000From000.Row005From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block093.Rows000From000.Row006From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block093.Rows000From000.Row007From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block093.Rows008From000.Row008From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block093.Rows008From000.Row009From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block093.Rows008From000.Row010From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block093.Rows008From000.Row011From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block093.Rows008From000.Row012From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block093.Rows008From000.Row013From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block093.Rows008From000.Row014From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block093.Rows008From000.Row015From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block093.Rows016From000.Row016From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block093.Rows016From000.Row017From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block093.Rows016From000.Row018From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block093.Rows016From000.Row019From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block093.Rows016From000.Row020From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block093.Rows016From000.Row021From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block093.Rows016From000.Row022From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block093.Rows016From000.Row023From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block093.Rows024From000.Row024From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block093.Rows024From000.Row025From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block093.Rows024From000.Row026From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block093.Rows024From000.Row027From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block093.Rows024From000.Row028From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block093.Rows024From000.Row029From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block093.Rows024From000.Row030From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block093.Rows024From000.Row031From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block093.Rows032From000.Row032From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block093.Rows032From000.Row033From000OK j hupper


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
    EN.Certificate.ReplaySquareRows.Block093.matrixQ (reflectUpperKeys keys)

theorem table_nonneg {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate table (fun K => tK K H w D) :=
  replayBlock_nonneg_upper H w D block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block093.matrixQ_eq
    (fun i j hij _ => keys_eq i j hij) weightsOK hD hmax hw

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := replayBlockTerms EN.Certificate.ReplaySquareRows.Block093.matrixQ
    (reflectUpperKeys keys)

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ block.flags.size) : ReplayTerms :=
  replayBlockTermsSlice EN.Certificate.ReplaySquareRows.Block093.matrixQ (reflectUpperKeys keys)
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


end EN.Certificate.ReplayVerifiedBlock.Block093
end
end
