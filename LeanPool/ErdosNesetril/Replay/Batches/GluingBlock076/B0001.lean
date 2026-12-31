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



public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingTemplateBridge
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
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P065
public import LeanPool.ErdosNesetril.Replay.Keys.P066
public import LeanPool.ErdosNesetril.Replay.Keys.P067
public import LeanPool.ErdosNesetril.Replay.Keys.P071
public import LeanPool.ErdosNesetril.Replay.Keys.P073

public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P059
public import LeanPool.ErdosNesetril.Replay.Keys.P068
public import LeanPool.ErdosNesetril.Replay.Keys.P069

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block076.Rows008From000

open EN.Certificate.ReplayGluingRows.Block076
    EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 012 starting at column 000. -/
noncomputable def Row012From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;v18201 v25621 v19018 v25983 v19018 v25983 v20807 v30303 v18613 v25839 v19506 v2671\
    9 v19506 v26719 v20932 v30749;v18204 v25627 v19022 v25989 v19030 v25994 v20810 v30306 v18617 v\
    25842 v19511 v26723 v19520 v26734 v20936 v30753;v27404 v27550 v32136 v32228 v27496 v27676 v331\
    14 v35035 v28266 v32190 v32205 v38177 v28353 v32311 v33156 v38216;v27406 v27531 v32134 v32226 \
    v27490 v27670 v33117 v35020 v28275 v32183 v32208 v38171 v28360 v32304 v33159 v38210;v27409 v27\
    546 v32131 v32223 v27498 v27678 v33107 v35034 v28276 v32194 v32187 v38174 v28359 v32315 v3314\
    9 v38219;v27399 v27516 v32133 v32225 v27469 v27640 v33111 v35014 v28258 v32159 v32202 v38150 v\
    28348 v32270 v33153 v38186;v27405 v27537 v32135 v32227 v27484 v27664 v33093 v35026 v28274 v321\
    68 v32172 v38160 v28358 v32289 v33135 v38195;v20104 v28459 v20226 v28690 v21096 v31399 v21181 \
    v31532 v20156 v28569 v20304 v28822 v21130 v31468 v21227 v31587;v20106 v28451 v20220 v28682 v21\
    098 v31388 v21177 v31527 v20150 v28561 v20298 v28814 v21120 v31434 v21209 v31565;v20105 v2844\
    4 v20214 v28675 v21097 v31385 v21175 v31525 v20144 v28554 v20292 v28807 v21125 v31442 v21214 v\
    31571;v20104 v28458 v20226 v28689 v21091 v31392 v21180 v31531 v20156 v28568 v20304 v28821 v211\
    28 v31464 v21226 v31586;v20106 v28436 v20220 v28667 v21093 v31379 v21171 v31520 v20150 v28546 \
    v20298 v28799 v21113 v31425 v21203 v31558;v22154 v25748 v26063 v28143 v22719 v26553 v30493 v34\
    895 v22893 v30426 v26985 v36781 v23250 v30901 v30984 v37883;v22157 v25749 v26066 v28139 v2272\
    3 v26554 v30497 v34874 v22897 v30427 v26991 v36788 v23254 v30903 v30989 v37886;v22158 v25751 v\
    26064 v28140 v22725 v26559 v30495 v34894 v22896 v30431 v26986 v36783 v23255 v30907 v30987 v378\
    89;v22146 v25739 v26062 v28142 v22710 v26543 v30486 v34880 v22886 v30418 v26984 v36780 v23242 \
    v30892 v30976 v37874;v22159 v25753 v26068 v28144 v22724 v26557 v30494 v34886 v22897 v30427 v26\
    989 v36784 v23254 v30903 v30986 v37884;v28443 v37039 v29735 v37106 v31383 v38808 v33564 v3931\
    8 v29093 v37296 v29847 v37424 v31739 v39005 v33720 v39669;v28446 v37042 v29727 v37104 v31386 v\
    38810 v33550 v39302 v29097 v37282 v29841 v37417 v31743 v38989 v33706 v39653;v28449 v37041 v297\
    37 v37101 v31390 v38812 v33568 v39321 v29100 v37298 v29849 v37427 v31747 v39008 v33724 v39672;\
    v28444 v37040 v29703 v37100 v31385 v38809 v33533 v39293 v29095 v37274 v29825 v37409 v31742 v38\
    980 v33689 v39644;v28434 v37038 v29734 v37105 v31377 v38797 v33557 v39310 v29083 v37289 v2984\
    6 v37423 v31732 v38997 v33713 v39661"

/-- Consecutive entries of Row012From000Witnesses, part 0. -/
noncomputable def Row012From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;v18201/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.P\
    art0001.maskMove183 v25621/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove222 v19018/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove255 v25983/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove281 v19018/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove302 v25983/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove331 v20807/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove352 v30303/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove402 v18613/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove444 v25839/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove478 v1\
    9506/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve506 v26719/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove529 v19506/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove552 v26719/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove587 v20932/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove609 v30749/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0005.maskMove657;v18204/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove182 v25627/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove222 v19022/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v25989/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v19030/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove302 v25994/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove331 \
    v20810/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move353 v30306/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove403 v18617/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove443 v25842/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove477 v19511/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove506 v26723/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove529 v19520/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove552 v26734/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove587 v20936/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove610 v30753/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove658;v27404/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove185 v27550\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove22\
    4 v32136/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove256 v32228/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove282 v27496/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove303 v27676/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove332 v33114/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove356 v35035/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove406 v28266/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove446 v32190/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove479 v32205/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove507 v38177/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove531 v28353/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove553 v323\
    11/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    588 v33156/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove613 v38216/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0005.maskMove661;v27406/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove185 v27531/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove224 v32134/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove256 v32226/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove282 v27490/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove303 v27670/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove332 v33117/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove356 v35020/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove406 v28275/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove446 v3\
    2183/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve479 v32208/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove507 v38171/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove531 v28360/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove553 v32304/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove588 v33159/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove613 v38210/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove661;v27409/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove185 v27546/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove224 v32131/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 v32223/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove282 v27498/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove303 \
    v27678/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move332 v33107/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove357 v35034/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove407 v28276/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove446 v32194/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove479 v32187/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove507 v38174/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove530 v28359/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove553 v32315/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove588 v33149/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove614 v38219/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove662;v27399\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove18\
    5 v27516/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove224 v32133/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove256 v32225/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove282 v27469/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove303 v27640/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove332 v33111/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove356 v35014/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove406 v28258/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove446 v32159/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove479 v32202/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove507 v38150/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove531 v283\
    48/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    553 v32270/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove588 v33153/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove613 v38186/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0005.maskMove661;v27405/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove185 v27537/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove224 v32135/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove257 v32227/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove282 v27484/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove303 v27664/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove332 v33093/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove357 v35026/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove407 v2\
    8274/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve446 v32168/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove479 v32172/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove507 v38160/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove531 v28358/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove553 v32289/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove588 v33135/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove614 v38195/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove662;v20104/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove190 v28459/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v20226/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove260 v28690/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove285 \
    v21096/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move308 v31399/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove336 v21181/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove367 v31532/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove417 v20156/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove451 v28569/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove484 v20304/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove510 v28822/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove534 v21130/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove556 v31468/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove591 v21227/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove622 v31587\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove67\
    0;v20106/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove190 v28451/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove229 v20220/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove260 v28682/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove285 v21098/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove310 v31388/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove335 v21177/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove365 v31527/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove415 v20150/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove451 v28561/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove484 v20298/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove510 v288\
    14/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    534 v21120/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove557 v31434/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove591 v21209/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove622 v31565/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0005.maskMove670;v20105/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove190 v28444/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v20214/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove260 v28675/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove285 v21097/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove310 v31385/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove336 v21175/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove367 v3\
    1525/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve417 v20144/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove451 v28554/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove484 v20292/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove510 v28807/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove534 v21125/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove557 v31442/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove591 v21214/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove622 v31571/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove670"

/-- Consecutive entries of Row012From000Witnesses, part 1. -/
noncomputable def Row012From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v20104/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove192 v28458/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v20226/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove261 \
    v28689/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move285 v21091/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove310 v31392/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove336 v21180/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove367 v31531/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove417 v20156/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove452 v28568/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove484 v20304/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove511 v28821/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove534 v21128/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove557 v31464/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove591 v21226\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove62\
    2 v31586/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.ma\
    skMove670;v20106/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove192 v28436/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove229 v20220/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove261 v28667/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove285 v21093/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove311 v31379/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove336 v21171/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove368 v31520/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove418 v20150/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove452 v28546/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove484 v202\
    98/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    511 v28799/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove534 v21113/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove557 v31425/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove591 v21203/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove623 v31558/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0005.maskMove671;v22154/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove201 v25748/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v26063/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v28143/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove289 v22719/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 v26553/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove339 v3\
    0493/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve378 v34895/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove424 v22893/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove456 v30426/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove489 v26985/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove515 v36781/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove538 v23250/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove562 v30901/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove594 v30984/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove633 v37883/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove677;v22157/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove201 v25749/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 \
    v26066/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move267 v28139/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove289 v22723/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove318 v26554/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove339 v30497/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove378 v34874/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove424 v22897/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove456 v30427/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove489 v26991/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove515 v36788/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove538 v23254/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove562 v30903\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove59\
    4 v30989/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove633 v37886/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0005.maskMove677;v22158/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove201 v25751/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove234 v26064/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove267 v28140/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove289 v22725/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 v26559/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove339 v30495/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove379 v34894/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove425 v22896/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove456 v304\
    31/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    489 v26986/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove515 v36783/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove538 v23255/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove562 v30907/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove594 v30987/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove634 v37889/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0005.maskMove678;v22146/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove201 v25739/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v26062/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v28142/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove289 v22710/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 v2\
    6543/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve339 v30486/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove378 v34880/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove424 v22886/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove456 v30418/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove489 v26984/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove516 v36780/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove538 v23242/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove562 v30892/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove594 v30976/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove633 v37874/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove677;v22159/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove201 \
    v25753/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move234 v26068/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove267 v28144/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove289 v22724/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove318 v26557/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove339 v30494/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove379 v34886/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove425 v22897/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove457 v30427/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove490 v26989/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove515 v36784/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove538 v23254\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove56\
    3 v30903/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove595 v30986/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove634 v37884/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0005.maskMove678;v28443/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove208 v37039/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove239 v29735/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove271 v37106/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove292 v31383/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove322 v38808/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove342 v33564/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v39318/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v290\
    93/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    466 v37296/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove495 v29847/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove519 v37424/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove542 v31739/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove572 v39005/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove600 v33720/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove638 v39669/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove682;v28446/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove208 v37042/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove239 v29727/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove271 v37104/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove292 v3\
    1386/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve323 v38810/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove342 v33550/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove383 v39302/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove429 v29097/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove466 v37282/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove495 v29841/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove519 v37417/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove542 v31743/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove573 v38989/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove600 v33706/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove638 v39653/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove682;\
    v28449/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move208 v37041/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove238 v29737/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove271 v37101/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove292 v31390/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove323 v38812/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove342 v33568/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v39321/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v29100/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove466 v37298/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove495 v29849/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove519 v37427\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove54\
    2 v31747/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove573 v39008/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove600 v33724/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove638 v39672/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0005.maskMove682"

/-- Consecutive entries of Row012From000Witnesses, part 2. -/
noncomputable def Row012From000WitnessesChunk2 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v28444/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove208 v37040/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove237 v29703/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove271 v37100/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove293 v31385/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove323 v38809/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove342 v33533/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v392\
    93/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    429 v29095/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove466 v37274/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove495 v29825/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove519 v37409/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove542 v31742/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove573 v38980/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove600 v33689/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove638 v39644/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove682;v28434/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove208 v37038/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove239 v29734/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove271 v3\
    7105/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve292 v31377/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove323 v38797/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove342 v33557/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove383 v39310/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove429 v29083/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove466 v37289/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove495 v29846/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove520 v37423/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove542 v31732/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove573 v38997/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove600 v33713/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove638 \
    v39661/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.mask\
    Move682"

/-- The serialization and relabeling witnesses for row 012 from column 000. -/
noncomputable def Row012From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  Row012From000WitnessesChunk0 ++ Row012From000WitnessesChunk1 ++ Row012From000WitnessesChunk2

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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
    ";;;;;;;;;;;;;v18215 v25640 v19048 v26015 v19048 v26015 v20819 v30317 v18632 v25858 v1954\
      5 v26760 v19545 v26760 v20949 v30769;v27413 v27553 v32147 v32243 v27503 v27683 v33100 v3\
      5040 v28268 v32198 v32192 v38179 v28341 v32319 v33142 v38222;v27414 v27533 v32146 v3224\
      1 v27494 v27674 v33102 v35021 v28276 v32187 v32194 v38174 v28345 v32308 v33144 v38213;v2\
      7418 v27548 v32143 v32238 v27508 v27688 v33098 v35039 v28275 v32208 v32183 v38171 v2834\
      4 v32329 v33140 v38230;v27402 v27518 v32145 v32240 v27473 v27644 v33099 v35015 v28261 v3\
      2163 v32191 v38155 v28340 v32274 v33141 v38189;v27409 v27539 v32131 v32242 v27488 v2766\
      8 v33089 v35028 v28274 v32172 v32168 v38160 v28343 v32293 v33131 v38200;v20114 v28469 v2\
      0231 v28700 v21098 v31401 v21184 v31535 v20161 v28579 v20309 v28832 v21120 v31456 v2122\
      1 v31579;v20113 v28454 v20223 v28685 v21097 v31385 v21175 v31525 v20153 v28564 v20301 v2\
      8817 v21117 v31431 v21207 v31563;v20107 v28447 v20216 v28678 v21098 v31388 v21177 v3152\
      7 v20146 v28557 v20294 v28810 v21118 v31439 v21212 v31569;v20114 v28465 v20231 v28696 v2\
      1094 v31395 v21183 v31534 v20161 v28575 v20309 v28828 v21119 v31454 v21220 v31578;v2011\
      3 v28439 v20223 v28670 v21093 v31379 v21171 v31520 v20153 v28549 v20301 v28802 v21110 v3\
      1422 v21200 v31555;v22162 v25761 v26084 v28167 v22729 v26568 v30501 v34900 v22900 v3043\
      6 v26997 v36794 v23259 v30913 v30994 v37895;v22172 v25767 v26099 v28163 v22745 v26575 v3\
      0517 v34875 v22911 v30443 v27013 v36814 v23274 v30926 v31015 v37913;v22173 v25776 v2609\
      0 v28164 v22747 v26595 v30513 v34899 v22910 v30454 v27004 v36807 v23275 v30937 v31011 v3\
      7921;v22149 v25746 v26077 v28166 v22714 v26551 v30490 v34881 v22889 v30423 v26991 v3678\
      8 v23246 v30898 v30981 v37880;v22174 v25781 v26104 v28168 v22746 v26590 v30508 v34888 v2\
      2911 v30443 v27008 v36802 v23274 v30926 v31006 v37904;v28455 v37054 v29747 v37120 v3138\
      6 v38822 v33572 v39328 v29107 v37304 v29853 v37431 v31743 v39015 v33728 v39679;v28470 v3\
      7053 v29732 v37118 v31404 v38821 v33554 v39307 v29129 v37286 v29844 v37420 v31766 v3899\
      4 v33710 v39658;v28476 v37046 v29752 v37116 v31405 v38829 v33582 v39340 v29135 v37311 v2\
      9857 v37437 v31767 v39027 v33738 v39691;v28461 v37042 v29708 v37104 v31401 v38814 v3353\
      7 v39298 v29120 v37278 v29830 v37413 v31763 v38985 v33693 v39649;v28440 v37050 v29743 v3\
      7119 v31380 v38806 v33561 v39315 v29090 v37293 v29849 v37427 v31736 v39002 v33717 v39666"

/-- Consecutive entries of Row013From000Witnesses, part 0. -/
noncomputable def Row013From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;v18215/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMo\
    ves.\
    Part0001.maskMove183 v25640/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove222 v19048/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove255 v26015/EN.Certificate.ReplayGluingRows.Block076.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0002.maskMove281 v19048/EN.Certificate.ReplayGluingRows.Block076.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove302 v26015/EN.Certificate.ReplayGluingRows.Bl\
    ock076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove331 v20819/EN.Certificate.ReplayGluin\
    gRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove352 v30317/EN.Certificate.Rep\
    layGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove402 v18632/EN.Certifi\
    cate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove444 v25858/EN\
    .Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove478 v\
    19545/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskM\
    ove506 v26760/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    04.maskMove529 v19545/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0004.maskMove552 v26760/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0004.maskMove587 v20949/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0004.maskMove609 v30769/EN.Certificate.ReplayGluingRows.Block076.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0005.maskMove657;v27413/EN.Certificate.ReplayGluingRows.Block076\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove185 v27553/EN.Certificate.ReplayGluingRows.\
    Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove224 v32147/EN.Certificate.ReplayGlu\
    ingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 v32243/EN.Certificate.R\
    eplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove282 v27503/EN.Certi\
    ficate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove303 v27683/\
    EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove33\
    2 v33100/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove356 v35040/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove406 v28268/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove446 v32198/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove479 v32192/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove507 v38179/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove530 v28341/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove553 v32319/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove588 v33142/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove613 v38222/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove661;v27414/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove184 v275\
    33/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    224 v32146/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove256 v32241/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove282 v27494/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove303 v27674/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove332 v33102/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove356 v35021/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove406 v28276/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove445 v32187/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove479 v32194/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove507 v38174/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove531 v28345/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove553 v3\
    2308/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve588 v33144/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove613 v38213/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0005.maskMove661;v27418/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove185 v27548/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove224 v32143/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove257 v32238/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove282 v27508/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove303 v27688/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove332 v33098/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove356 v35039/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove406 v28275/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove445 \
    v32208/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move479 v32183/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove507 v38171/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove530 v28344/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove553 v32329/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove588 v33140/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove613 v38230/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove661;v27402/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove185 v27518/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove224 v32145/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 v32240/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove282 v27473\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove30\
    3 v27644/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove332 v33099/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove356 v35015/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove406 v28261/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove446 v32163/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove479 v32191/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove507 v38155/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove531 v28340/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove553 v32274/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove588 v33141/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove613 v38189/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove661;v274\
    09/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    184 v27539/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove224 v32131/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove257 v32242/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove282 v27488/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove303 v27668/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove332 v33089/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove357 v35028/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove407 v28274/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove445 v32172/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove479 v32168/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove507 v38160/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove530 v2\
    8343/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve553 v32293/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove588 v33131/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove614 v38200/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0005.maskMove662;v20114/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove190 v28469/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v20231/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove260 v28700/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove285 v21098/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove308 v31401/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove335 v21184/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove365 v31535/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove415 \
    v20161/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move451 v28579/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove484 v20309/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove510 v28832/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove534 v21120/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove556 v31456/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove591 v21221/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove622 v31579/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove670;v20113/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove191 v28454/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v20223/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove260 v28685\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove28\
    5 v21097/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove309 v31385/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove335 v21175/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove365 v31525/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove415 v20153/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove451 v28564/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove484 v20301/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove510 v28817/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove534 v21117/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove556 v31431/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove591 v21207/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove622 v315\
    63/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove\
    670;v20107/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove191 v28447/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove229 v20216/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove260 v28678/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove285 v21098/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove307 v31388/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove336 v21177/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove367 v31527/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove417 v20146/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove451 v28557/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove484 v20294/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove510 v2\
    8810/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve534 v21118/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove556 v31439/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove591 v21212/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove622 v31569/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0005.maskMove670;v20114/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove192 v28465/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v20231/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove261 v28696/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove285 v21094/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove308 v31395/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove336 v21183/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove368 \
    v31534/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move418 v20161/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove452 v28575/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove484 v20309/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove511 v28828/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove534 v21119/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove556 v31454/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove591 v21220/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove622 v31578/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove670"

/-- Consecutive entries of Row013From000Witnesses, part 1. -/
noncomputable def Row013From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v20113/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove193 v28439/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v20223\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove26\
    1 v28670/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove285 v21093/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove309 v31379/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove335 v21171/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove366 v31520/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove416 v20153/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove452 v28549/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove484 v20301/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove511 v28802/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove534 v21110/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove557 v31422/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove591 v212\
    00/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    623 v31555/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.\
    maskMove671;v22162/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove201 v25761/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove234 v26084/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove267 v28167/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove289 v22729/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 v26568/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove339 v30501/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove378 v34900/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove424 v22900/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove456 v30436/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove489 v2\
    6997/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve516 v36794/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove538 v23259/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove562 v30913/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove594 v30994/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove633 v37895/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0005.maskMove677;v22172/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove201 v25767/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v26099/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v28163/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove289 v22745/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 v26575/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove339 \
    v30517/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move378 v34875/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove424 v22911/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove456 v30443/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove489 v27013/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove516 v36814/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove538 v23274/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove562 v30926/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove594 v31015/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove633 v37913/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove677;v22173/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove201 v25776\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove23\
    4 v26090/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove267 v28164/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove289 v22747/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove318 v26595/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove339 v30513/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove379 v34899/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove424 v22910/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove456 v30454/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove489 v27004/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove515 v36807/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove538 v23275/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove562 v309\
    37/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    594 v31011/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove634 v37921/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0005.maskMove677;v22149/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove201 v25746/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove234 v26077/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove267 v28166/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove289 v22714/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 v26551/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove339 v30490/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove378 v34881/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove424 v22889/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove456 v3\
    0423/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve489 v26991/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove516 v36788/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove539 v23246/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove562 v30898/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove594 v30981/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove633 v37880/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove677;v22174/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove201 v25781/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v26104/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v28168/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove289 v22746/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 \
    v26590/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move339 v30508/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove379 v34888/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove425 v22911/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove457 v30443/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove490 v27008/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove516 v36802/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove539 v23274/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove563 v30926/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove595 v31006/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove634 v37904/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove678;v28455\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove20\
    8 v37054/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove238 v29747/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove271 v37120/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove292 v31386/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove322 v38822/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove342 v33572/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v39328/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v29107/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove466 v37304/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove495 v29853/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove520 v37431/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove542 v317\
    43/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    572 v39015/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove600 v33728/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove638 v39679/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0005.maskMove682;v28470/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove208 v37053/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove238 v29732/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove271 v37118/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove293 v31404/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove322 v38821/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove343 v33554/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v39307/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v2\
    9129/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve466 v37286/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove495 v29844/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove520 v37420/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove542 v31766/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove572 v38994/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove600 v33710/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove638 v39658/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove682;v28476/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove208 v37046/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove237 v29752/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove271 v37116/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove292 \
    v31405/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move322 v38829/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove342 v33582/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove383 v39340/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove429 v29135/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove466 v37311/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove495 v29857/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove520 v37437/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove542 v31767/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove572 v39027/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove600 v33738/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove638 v39691\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove68\
    2;v28461/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove208 v37042/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove237 v29708/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove271 v37104/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove293 v31401/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove323 v38814/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove343 v33537/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v39298/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v29120/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove466 v37278/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove495 v29830/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove519 v374\
    13/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    542 v31763/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove573 v38985/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove600 v33693/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove638 v39649/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0005.maskMove682"

/-- Consecutive entries of Row013From000Witnesses, part 2. -/
noncomputable def Row013From000WitnessesChunk2 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v28440/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove208 v37050/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove239 v29743/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove271 v37119/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove292 v31380/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove322 v38806/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove342 v33561/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v3\
    9315/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve429 v29090/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove466 v37293/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove495 v29849/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove520 v37427/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove543 v31736/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove572 v39002/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove600 v33717/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove638 v39666/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove682"

/-- The serialization and relabeling witnesses for row 013 from column 000. -/
noncomputable def Row013From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  Row013From000WitnessesChunk0 ++ Row013From000WitnessesChunk1 ++ Row013From000WitnessesChunk2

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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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

end EN.Certificate.ReplayGluingRows.Block076.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block076.Rows008From000

open EN.Certificate.ReplayGluingRows.Block076
    EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 014 starting at column 000. -/
noncomputable def Row014From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;v31309 v31649 v32369 v32465 v32369 v32465 v35473 v35497 v38250 v43862 v38485 v43\
    920 v38485 v43920 v40359 v44177;v31305 v31645 v32366 v32462 v32340 v32436 v35462 v35486 v3825\
    1 v43861 v38487 v43919 v38486 v43916 v40360 v44176;v31298 v31634 v32358 v32454 v32362 v32458 v\
    35472 v35496 v38247 v43853 v38473 v43896 v38482 v43907 v40357 v44168;v31305 v31645 v32366 v324\
    62 v32340 v32436 v35462 v35486 v38251 v43861 v38487 v43919 v38486 v43916 v40360 v44176;v31308 \
    v31648 v32368 v32464 v32353 v32449 v35469 v35493 v38242 v43847 v38467 v43889 v38478 v43902 v40\
    352 v44163;v28463 v34957 v28694 v34999 v33329 v39188 v33578 v39344 v28573 v35288 v28826 v3533\
    9 v33367 v39266 v33656 v39435;v28437 v34954 v28668 v34996 v33312 v39143 v33536 v39299 v28547 v\
    35271 v28800 v35322 v33350 v39221 v33614 v39390;v28445 v34950 v28676 v34992 v33326 v39152 v335\
    53 v39308 v28555 v35263 v28808 v35314 v33364 v39230 v33631 v39399;v28464 v34958 v28695 v35000 \
    v33331 v39187 v33579 v39343 v28574 v35289 v28827 v35340 v33369 v39265 v33657 v39434;v28452 v34\
    955 v28683 v34997 v33320 v39133 v33545 v39289 v28562 v35272 v28815 v35323 v33358 v39211 v3362\
    3 v39380;v28279 v28364 v28585 v28838 v32209 v32330 v35291 v35342 v38245 v38481 v38332 v38589 v\
    43848 v43903 v43954 v44015;v28264 v28350 v28571 v28824 v32164 v32275 v35278 v35329 v38249 v384\
    83 v38336 v38593 v43852 v43905 v43956 v44017;v28271 v28355 v28576 v28829 v32199 v32320 v35290 \
    v35341 v38247 v38482 v38333 v38590 v43853 v43907 v43958 v44019;v28278 v28362 v28583 v28836 v32\
    173 v32294 v35282 v35333 v38239 v38477 v38326 v38583 v43841 v43898 v43949 v44010;v28280 v2836\
    5 v28586 v28839 v32188 v32309 v35287 v35338 v38249 v38483 v38334 v38591 v43852 v43905 v43955 v\
    44016;v37220 v37315 v37315 v37439 v40986 v41064 v41586 v41635 v40986 v41586 v41064 v41635 v451\
    26 v45261 v45261 v45406;v37221 v37314 v37312 v37438 v40981 v41061 v41583 v41632 v40974 v41579 \
    v41039 v41628 v45121 v45240 v45216 v45388;v37211 v37294 v37300 v37428 v40959 v41012 v41555 v41\
    604 v40989 v41585 v41065 v41634 v45125 v45225 v45246 v45395;v37211 v37300 v37294 v37428 v4098\
    9 v41065 v41585 v41634 v40959 v41555 v41012 v41604 v45125 v45246 v45225 v45395;v37221 v37312 v\
    37314 v37438 v40974 v41039 v41579 v41628 v40981 v41583 v41061 v41632 v45121 v45216 v45240 v453\
    88"

/-- Consecutive entries of Row014From000Witnesses, part 0. -/
noncomputable def Row014From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;v31309/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves\
    .Part0001.maskMove186 v31649/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove225 v32369/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove258 v32465/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove283 v32369/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove304 v32465/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove333 v35473/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove358 v35497/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove408 v38250/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove448 v43862/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove481 \
    v38485/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move508 v43920/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove532 v38485/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove554 v43920/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove589 v40359/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove615 v44177/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0005.maskMove663;v31305/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove187 v31645/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v32366/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove258 v32462/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove283 v32340/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove304 v32436\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove33\
    3 v35462/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove360 v35486/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove410 v38251/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove448 v43861/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove481 v38487/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove508 v43919/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove532 v38486/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove554 v43916/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove589 v40360/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove617 v44176/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove665;v31298/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove186 v316\
    34/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    225 v32358/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove258 v32454/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove283 v32362/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove304 v32458/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove333 v35472/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove359 v35496/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove409 v38247/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove447 v43853/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove480 v38473/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove508 v43896/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove532 v38482/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove554 v4\
    3907/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve589 v40357/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove616 v44168/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0005.maskMove664;v31305/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove189 v31645/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove228 v32366/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove259 v32462/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove284 v32340/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove305 v32436/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove334 v35462/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove364 v35486/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove414 v38251/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove450 \
    v43861/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move483 v38487/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove509 v43919/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove533 v38486/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove555 v43916/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove590 v40360/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove620 v44176/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove668;v31308/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove187 v31648/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v32368/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove258 v32464/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove283 v32353\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove30\
    4 v32449/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove333 v35469/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove361 v35493/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove411 v38242/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove447 v43847/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove480 v38467/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove508 v43889/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove532 v38478/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove554 v43902/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove589 v40352/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove618 v44163/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove666;v284\
    63/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    194 v34957/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove230 v28694/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove262 v34999/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove286 v33329/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove312 v39188/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove337 v33578/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove369 v39344/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove419 v28573/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v35288/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove485 v28826/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove512 v35339/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove535 v3\
    3367/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve558 v39266/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove592 v33656/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove624 v39435/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0005.maskMove672;v28437/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove194 v34954/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove230 v28668/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v34996/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove286 v33312/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove313 v39143/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v33536/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove369 v39299/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove419 \
    v28547/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move453 v35271/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove485 v28800/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove512 v35322/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove535 v33350/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove559 v39221/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove592 v33614/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove624 v39390/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove672;v28445/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove194 v34950/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove230 v28676/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v34992\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove28\
    6 v33326/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove313 v39152/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove337 v33553/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove369 v39308/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove419 v28555/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove453 v35263/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove485 v28808/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove512 v35314/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove535 v33364/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove559 v39230/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove592 v33631/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove624 v393\
    99/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove\
    672;v28464/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove194 v34958/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove230 v28695/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove262 v35000/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove286 v33331/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove312 v39187/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v33579/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove369 v39343/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove419 v28574/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v35289/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove485 v28827/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove512 v3\
    5340/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve535 v33369/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove558 v39265/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove592 v33657/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove624 v39434/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0005.maskMove672;v28452/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove194 v34955/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove231 v28683/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v34997/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove287 v33320/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove313 v39133/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v33545/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove369 \
    v39289/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move419 v28562/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove453 v35272/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove486 v28815/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove512 v35323/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove536 v33358/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove559 v39211/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove592 v33623/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove624 v39380/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove672"

/-- Consecutive entries of Row014From000Witnesses, part 1. -/
noncomputable def Row014From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v28279/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove203 v28364/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v28585\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove26\
    8 v28838/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove290 v32209/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove319 v32330/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove340 v35291/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove380 v35342/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove426 v38245/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove458 v38481/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove491 v38332/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove517 v38589/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove540 v43848/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove564 v43903/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove596 v439\
    54/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    635 v44015/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.\
    maskMove679;v28264/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove202 v28350/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove235 v28571/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove268 v28824/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove290 v32164/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove319 v32275/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v35278/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove380 v35329/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove426 v38249/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove458 v38483/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove491 v3\
    8336/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve517 v38593/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove540 v43852/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove564 v43905/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove596 v43956/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove635 v44017/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0005.maskMove679;v28271/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove202 v28355/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v28576/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v28829/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove290 v32199/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove319 v32320/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 \
    v35290/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move381 v35341/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove427 v38247/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove458 v38482/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove491 v38333/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove517 v38590/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove540 v43853/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove564 v43907/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove596 v43958/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove636 v44019/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove680;v28278/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove203 v28362\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove23\
    5 v28583/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove268 v28836/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove290 v32173/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove319 v32294/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove340 v35282/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove380 v35333/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove426 v38239/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove458 v38477/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove491 v38326/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove517 v38583/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove540 v43841/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove564 v438\
    98/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    596 v43949/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove635 v44010/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0005.maskMove679;v28280/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove203 v28365/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove235 v28586/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove268 v28839/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove290 v32188/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove319 v32309/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v35287/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove381 v35338/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove427 v38249/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove460 v3\
    8483/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve492 v38334/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove517 v38591/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove540 v43852/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove566 v43905/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove597 v43955/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove636 v44016/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove680;v37220/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove209 v37315/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v37315/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v37439/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v40986/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove324 \
    v41064/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move344 v41586/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove384 v41635/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove430 v40986/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove467 v41586/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove497 v41064/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove521 v41635/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove545 v45126/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove574 v45261/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove601 v45261/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove639 v45406/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove683;v37221\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove20\
    9 v37314/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove241 v37312/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove272 v37438/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove295 v40981/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove324 v41061/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove344 v41583/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove384 v41632/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove430 v40974/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove467 v41579/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove497 v41039/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove521 v41628/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove545 v451\
    21/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    578 v45240/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove601 v45216/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove639 v45388/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0005.maskMove684;v37211/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove209 v37294/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove241 v37300/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v37428/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v40959/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove324 v41012/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove344 v41555/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove384 v41604/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove430 v4\
    0989/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve467 v41585/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove496 v41065/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove521 v41634/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove544 v45125/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove575 v45225/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove601 v45246/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove639 v45395/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove683;v37211/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove211 v37300/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v37294/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v37428/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 \
    v40989/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move324 v41065/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove344 v41585/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove385 v41634/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove431 v40959/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove467 v41555/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove497 v41012/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove521 v41604/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove545 v45125/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove578 v45246/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove601 v45225/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove639 v45395\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove68\
    4;v37221/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove211 v37312/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove241 v37314/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove272 v37438/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove294 v40974/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove324 v41039/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove344 v41579/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove384 v41628/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove430 v40981/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove467 v41583/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove497 v41061/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove521 v416\
    32/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    545 v45121/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove575 v45216/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove601 v45240/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove639 v45388/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0005.maskMove683"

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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
    ";;;;;;;;;;;;;;;v31302 v31642 v32337 v32433 v32337 v32433 v35458 v35482 v38253 v43859 v38489 v4\
    3914 v38489 v43914 v40362 v44174;v31294 v31630 v32335 v32431 v32360 v32456 v35461 v35485 v3824\
    8 v43851 v38474 v43894 v38484 v43906 v40358 v44167;v31303 v31643 v32338 v32434 v32338 v32434 v\
    35459 v35483 v38255 v43860 v38491 v43915 v38491 v43915 v40364 v44175;v31304 v31644 v32339 v324\
    35 v32351 v32447 v35460 v35484 v38243 v43845 v38468 v43887 v38480 v43901 v40354 v44162;v28467 \
    v34945 v28698 v34987 v33332 v39185 v33580 v39341 v28577 v35285 v28830 v35336 v33370 v39263 v33\
    658 v39432;v28441 v34943 v28672 v34985 v33314 v39141 v33538 v39297 v28551 v35269 v28804 v3532\
    0 v33352 v39219 v33616 v39388;v28449 v34942 v28680 v34984 v33328 v39150 v33555 v39306 v28559 v\
    35262 v28812 v35313 v33366 v39228 v33633 v39397;v28471 v34946 v28702 v34988 v33334 v39184 v335\
    82 v39340 v28581 v35286 v28834 v35337 v33372 v39262 v33660 v39431;v28456 v34944 v28687 v34986 \
    v33322 v39131 v33547 v39287 v28566 v35270 v28819 v35321 v33360 v39209 v33625 v39378;v28270 v28\
    337 v28558 v28811 v32206 v32327 v35264 v35315 v38246 v38472 v38319 v38576 v43849 v43892 v4394\
    3 v44004;v28260 v28333 v28554 v28807 v32162 v32273 v35260 v35311 v38248 v38474 v38323 v38580 v\
    43851 v43894 v43945 v44006;v28267 v28334 v28555 v28808 v32197 v32318 v35263 v35314 v38247 v384\
    73 v38320 v38577 v43853 v43896 v43947 v44008;v28269 v28336 v28557 v28810 v32171 v32292 v35261 \
    v35312 v38241 v38471 v38318 v38575 v43843 v43891 v43942 v44003;v28271 v28338 v28559 v28812 v32\
    186 v32307 v35262 v35313 v38248 v38474 v38321 v38578 v43851 v43894 v43944 v44005;v37214 v3727\
    0 v37279 v37415 v40978 v41046 v41557 v41606 v40987 v41575 v41057 v41624 v45127 v45258 v45260 v\
    45405;v37213 v37269 v37277 v37414 v40977 v41045 v41556 v41605 v40974 v41570 v41037 v41619 v451\
    21 v45238 v45215 v45387;v37208 v37264 v37274 v37409 v40957 v41008 v41550 v41599 v40988 v41572 \
    v41058 v41621 v45124 v45223 v45245 v45393;v37209 v37265 v37273 v37410 v40979 v41047 v41554 v41\
    603 v40959 v41553 v41010 v41602 v45125 v45244 v45224 v45394;v37212 v37268 v37278 v37413 v4097\
    2 v41035 v41552 v41601 v40983 v41574 v41056 v41623 v45120 v45214 v45239 v45386"

/-- Consecutive entries of Row015From000Witnesses, part 0. -/
noncomputable def Row015From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;;v31302/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mask\
    Move\
    s.Part0001.maskMove186 v31642/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0001.maskMove225 v32337/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0002.maskMove258 v32433/EN.Certificate.ReplayGluingRows.Block076.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0002.maskMove283 v32337/EN.Certificate.ReplayGluingRows.Block076\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove304 v32433/EN.Certificate.ReplayGluingRows.\
    Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove333 v35458/EN.Certificate.ReplayGlu\
    ingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove358 v35482/EN.Certificate.R\
    eplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove408 v38253/EN.Certi\
    ficate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove448 v43859/\
    EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove48\
    1 v38489/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove508 v43914/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove532 v38489/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove554 v43914/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove589 v40362/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove615 v44174/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0005.maskMove663;v31294/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove186 v31630/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove225 v32335/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove258 v32431/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove283 v32360/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove304 v324\
    56/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    333 v35461/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove359 v35485/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove409 v38248/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove447 v43851/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove480 v38474/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove508 v43894/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove532 v38484/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove554 v43906/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove589 v40358/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove616 v44167/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove664;v31303/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove186 v3\
    1643/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve225 v32338/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove258 v32434/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove283 v32338/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove305 v32434/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove334 v35459/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove358 v35483/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove408 v38255/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove450 v43860/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove483 v38491/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove508 v43915/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove532 v38491/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove555 \
    v43915/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move590 v40364/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove615 v44175/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0005.maskMove663;v31304/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove186 v31644/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove225 v32339/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove258 v32435/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove283 v32351/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove304 v32447/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove333 v35460/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove359 v35484/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove409 v38243\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove44\
    7 v43845/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove480 v38468/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove508 v43887/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove532 v38480/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove554 v43901/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove589 v40354/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove618 v44162/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove666;v28467/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove194 v34945/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove230 v28698/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v34987/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove286 v333\
    32/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    312 v39185/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove337 v33580/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove369 v39341/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove419 v28577/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove453 v35285/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove485 v28830/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove512 v35336/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove535 v33370/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove558 v39263/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove592 v33658/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove624 v39432/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove672;v2\
    8441/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve194 v34943/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove230 v28672/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove262 v34985/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove286 v33314/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove313 v39141/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v33538/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove369 v39297/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove419 v28551/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v35269/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove485 v28804/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove512 v35320/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove535 \
    v33352/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move559 v39219/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove592 v33616/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove624 v39388/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0005.maskMove672;v28449/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove194 v34942/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove230 v28680/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v34984/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove286 v33328/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove313 v39150/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v33555/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove369 v39306\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove41\
    9 v28559/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove453 v35262/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove485 v28812/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove512 v35313/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove535 v33366/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove559 v39228/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove592 v33633/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove624 v39397/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove672;v28471/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove194 v34946/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove230 v28702/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v349\
    88/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    286 v33334/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove312 v39184/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove337 v33582/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove369 v39340/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove419 v28581/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove453 v35286/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove485 v28834/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove512 v35337/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove535 v33372/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove558 v39262/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove592 v33660/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove624 v3\
    9431/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMo\
    ve672;v28456/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove194 v34944/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove230 v28687/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove262 v34986/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove286 v33322/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove313 v39131/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v33547/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove369 v39287/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove419 v28566/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v35270/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove486 v28819/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove512 \
    v35321/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move536 v33360/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove559 v39209/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove592 v33625/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove624 v39378/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0005.maskMove672;v28270/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove203 v28337/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v28558/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v28811/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove290 v32206/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove319 v32327/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v35264\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove38\
    0 v35315/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove426 v38246/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove459 v38472/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove491 v38319/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove517 v38576/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove540 v43849/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove564 v43892/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove596 v43943/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove635 v44004/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove679"

/-- Consecutive entries of Row015From000Witnesses, part 1. -/
noncomputable def Row015From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v28260/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove202 v28333/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v285\
    54/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    268 v28807/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove290 v32162/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove319 v32273/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove340 v35260/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove380 v35311/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove426 v38248/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove459 v38474/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove491 v38323/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove517 v38580/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove540 v43851/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove565 v43894/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove596 v4\
    3945/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve635 v44006/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    5.maskMove679;v28267/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove203 v28334/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove235 v28555/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove268 v28808/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove290 v32197/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove319 v32318/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v35263/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove381 v35314/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove427 v38247/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove459 v38473/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove491 \
    v38320/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move517 v38577/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove540 v43853/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove565 v43896/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove596 v43947/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove636 v44008/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0005.maskMove680;v28269/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove203 v28336/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v28557/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v28810/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove290 v32171/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove319 v32292\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove34\
    0 v35261/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove380 v35312/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove426 v38241/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove458 v38471/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove491 v38318/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove517 v38575/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove540 v43843/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove564 v43891/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove596 v43942/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove635 v44003/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove679;v28271/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove203 v283\
    38/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    235 v28559/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove268 v28812/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove290 v32186/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove319 v32307/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove340 v35262/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove381 v35313/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove427 v38248/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove461 v38474/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove492 v38321/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove517 v38578/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove540 v43851/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove567 v4\
    3894/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve597 v43944/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove636 v44005/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0005.maskMove680;v37214/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove210 v37270/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove241 v37279/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v37415/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v40978/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove324 v41046/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove344 v41557/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove385 v41606/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove431 v40987/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove468 \
    v41575/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move496 v41057/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove521 v41624/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove544 v45127/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove574 v45258/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove601 v45260/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove639 v45405/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove683;v37213/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove210 v37269/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v37277/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v37414/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v40977\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove32\
    4 v41045/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove344 v41556/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove385 v41605/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove431 v40974/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove468 v41570/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove496 v41037/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove521 v41619/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove544 v45121/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove579 v45238/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove601 v45215/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove639 v45387/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove684;v372\
    08/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    210 v37264/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove241 v37274/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove272 v37409/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove294 v40957/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove325 v41008/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove344 v41550/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove385 v41599/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove430 v40988/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove468 v41572/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove496 v41058/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove521 v41621/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove544 v4\
    5124/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve575 v45223/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove601 v45245/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove639 v45393/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0005.maskMove683;v37209/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove210 v37265/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v37273/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v37410/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v40979/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v41047/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove344 v41554/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove385 v41603/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove431 \
    v40959/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move468 v41553/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove497 v41010/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove521 v41602/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove545 v45125/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove579 v45244/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove601 v45224/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove639 v45394/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove684;v37212/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove210 v37268/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v37278/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v37413\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove29\
    4 v40972/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove325 v41035/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove344 v41552/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove385 v41601/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove431 v40983/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove467 v41574/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove496 v41056/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove521 v41623/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove544 v45120/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove575 v45214/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove601 v45239/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove639 v453\
    86/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove\
    683"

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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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

end EN.Certificate.ReplayGluingRows.Block076.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block076.Rows016From000

open EN.Certificate.ReplayGluingRows.Block076
    EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 016 starting at column 000. -/
noncomputable def Row016From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;v31293 v31628 v32355 v32451 v32355 v32451 v35471 v35495 v38246 v43849 v38472 v\
    43892 v38472 v43892 v40356 v44165;v31294 v31630 v32360 v32456 v32335 v32431 v35461 v35485 v382\
    48 v43851 v38484 v43906 v38474 v43894 v40358 v44167;v31295 v31631 v32361 v32457 v32349 v32445 \
    v35468 v35492 v38241 v43843 v38466 v43885 v38471 v43891 v40351 v44159;v28466 v34959 v28697 v35\
    001 v33325 v39173 v33571 v39329 v28576 v35290 v28829 v35341 v33363 v39251 v33649 v39420;v2844\
    0 v34956 v28671 v34998 v33310 v39138 v33534 v39294 v28550 v35273 v28803 v35324 v33348 v39216 v\
    33612 v39385;v28448 v34951 v28679 v34993 v33324 v39147 v33551 v39303 v28558 v35264 v28811 v353\
    15 v33362 v39225 v33629 v39394;v28470 v34959 v28701 v35001 v33327 v39172 v33572 v39328 v28580 \
    v35290 v28833 v35341 v33365 v39250 v33650 v39419;v28455 v34956 v28686 v34998 v33318 v39128 v33\
    543 v39284 v28565 v35273 v28818 v35324 v33356 v39206 v33621 v39375;v28276 v28359 v28580 v2883\
    3 v32194 v32315 v35290 v35341 v38248 v38484 v38337 v38594 v43851 v43906 v43958 v44019;v28258 v\
    28348 v28569 v28822 v32159 v32270 v35277 v35328 v38253 v38489 v38351 v38608 v43859 v43914 v439\
    67 v44028;v28266 v28353 v28574 v28827 v32190 v32311 v35289 v35340 v38251 v38487 v38342 v38599 \
    v43861 v43919 v43971 v44032;v28274 v28358 v28579 v28832 v32168 v32289 v35281 v35332 v38243 v38\
    480 v38331 v38588 v43845 v43901 v43953 v44014;v28275 v28360 v28581 v28834 v32183 v32304 v3528\
    6 v35337 v38255 v38491 v38346 v38603 v43860 v43915 v43964 v44025;v37217 v37305 v37305 v37432 v\
    40988 v41066 v41587 v41636 v40988 v41587 v41066 v41636 v45124 v45255 v45255 v45402;v37218 v373\
    04 v37303 v37431 v40984 v41063 v41585 v41634 v40975 v41581 v41041 v41630 v45119 v45237 v45213 \
    v45385;v37207 v37290 v37296 v37424 v40960 v41014 v41557 v41606 v40991 v41583 v41068 v41632 v45\
    123 v45222 v45243 v45392;v37207 v37296 v37290 v37424 v40991 v41068 v41583 v41632 v40960 v4155\
    7 v41014 v41606 v45123 v45243 v45222 v45392;v37218 v37303 v37304 v37431 v40975 v41041 v41581 v\
    41630 v40984 v41585 v41063 v41634 v45119 v45213 v45237 v45385"

/-- Consecutive entries of Row016From000Witnesses, part 0. -/
noncomputable def Row016From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;;;v31293/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMov\
    es.Part0001.maskMove186 v31628/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove225 v32355/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove258 v32451/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove283 v32355/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove304 v32451/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove333 v35471/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove358 v35495/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove408 v38246/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove448 v43849\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove48\
    1 v38472/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove508 v43892/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove532 v38472/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove554 v43892/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove589 v40356/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove615 v44165/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0005.maskMove663;v31294/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove189 v31630/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove228 v32360/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove259 v32456/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove284 v32335/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove305 v324\
    31/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    334 v35461/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove364 v35485/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove414 v38248/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove450 v43851/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove483 v38484/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove509 v43906/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove533 v38474/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove555 v43894/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove590 v40358/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove620 v44167/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove668;v31295/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove187 v3\
    1631/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve226 v32361/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove258 v32457/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove283 v32349/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove304 v32445/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove333 v35468/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove361 v35492/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove411 v38241/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove447 v43843/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove480 v38466/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove508 v43885/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove532 v38471/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove554 \
    v43891/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move589 v40351/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove618 v44159/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0005.maskMove666;v28466/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove194 v34959/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove230 v28697/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v35001/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove286 v33325/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove312 v39173/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v33571/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove369 v39329/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove419 v28576\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove45\
    3 v35290/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove485 v28829/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove512 v35341/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove535 v33363/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove558 v39251/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove592 v33649/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove624 v39420/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove672;v28440/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove194 v34956/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove230 v28671/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v34998/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove286 v333\
    10/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    313 v39138/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove337 v33534/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove369 v39294/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove419 v28550/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove453 v35273/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove485 v28803/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove512 v35324/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove535 v33348/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove559 v39216/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove592 v33612/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove624 v39385/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove672;v2\
    8448/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve194 v34951/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove230 v28679/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove262 v34993/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove286 v33324/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove312 v39147/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v33551/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove369 v39303/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove419 v28558/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v35264/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove485 v28811/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove512 v35315/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove535 \
    v33362/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move558 v39225/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove592 v33629/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove624 v39394/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0005.maskMove672;v28470/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove194 v34959/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove231 v28701/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v35001/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove287 v33327/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove312 v39172/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v33572/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove369 v39328\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove41\
    9 v28580/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove453 v35290/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove486 v28833/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove512 v35341/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove536 v33365/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove558 v39250/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove592 v33650/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove624 v39419/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove672;v28455/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove194 v34956/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove231 v28686/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v349\
    98/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    287 v33318/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove313 v39128/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove337 v33543/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove369 v39284/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove419 v28565/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove453 v35273/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove486 v28818/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove512 v35324/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove536 v33356/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove559 v39206/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove592 v33621/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove624 v3\
    9375/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMo\
    ve672;v28276/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove202 v28359/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove235 v28580/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove268 v28833/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove290 v32194/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove319 v32315/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v35290/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove380 v35341/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove426 v38248/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove458 v38484/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove491 v38337/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove517 \
    v38594/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move540 v43851/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove564 v43906/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove596 v43958/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove635 v44019/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0005.maskMove679;v28258/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove202 v28348/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v28569/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v28822/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove290 v32159/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove319 v32270/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v35277\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove38\
    0 v35328/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove426 v38253/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove459 v38489/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove491 v38351/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove517 v38608/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove540 v43859/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove564 v43914/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove596 v43967/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove635 v44028/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove679"

/-- Consecutive entries of Row016From000Witnesses, part 1. -/
noncomputable def Row016From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v28266/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove202 v28353/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v285\
    74/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    268 v28827/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove290 v32190/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove319 v32311/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove340 v35289/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove380 v35340/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove426 v38251/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove458 v38487/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove491 v38342/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove517 v38599/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove540 v43861/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove564 v43919/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove596 v4\
    3971/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve635 v44032/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    5.maskMove679;v28274/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove202 v28358/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove235 v28579/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove268 v28832/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove290 v32168/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove319 v32289/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v35281/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove380 v35332/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove426 v38243/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove458 v38480/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove491 \
    v38331/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move517 v38588/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove540 v43845/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove564 v43901/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove596 v43953/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove635 v44014/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0005.maskMove679;v28275/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove202 v28360/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v28581/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v28834/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove290 v32183/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove319 v32304\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove34\
    0 v35286/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove381 v35337/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove427 v38255/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove461 v38491/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove492 v38346/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove517 v38603/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove540 v43860/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove564 v43915/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove597 v43964/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove636 v44025/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove680;v37217/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove209 v373\
    05/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    241 v37305/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove272 v37432/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove294 v40988/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove324 v41066/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove344 v41587/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove385 v41636/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove430 v40988/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove467 v41587/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove496 v41066/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove521 v41636/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove544 v45124/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove574 v4\
    5255/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve601 v45255/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove639 v45402/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0005.maskMove683;v37218/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove209 v37304/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove241 v37303/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v37431/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 v40984/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove324 v41063/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove344 v41585/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove384 v41634/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove430 v40975/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove467 \
    v41581/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move497 v41041/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove521 v41630/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove545 v45119/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove578 v45237/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove601 v45213/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove639 v45385/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove684;v37207/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove209 v37290/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v37296/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v37424/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v40960\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove32\
    4 v41014/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove344 v41557/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove384 v41606/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove430 v40991/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove468 v41583/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove496 v41068/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove521 v41632/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove544 v45123/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove574 v45222/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove601 v45243/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove639 v45392/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove683;v372\
    07/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    211 v37296/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove241 v37290/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove272 v37424/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove295 v40991/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove325 v41068/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove344 v41583/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove385 v41632/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove431 v40960/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove467 v41557/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove497 v41014/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove521 v41606/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove545 v4\
    5123/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve576 v45243/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove601 v45222/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove639 v45392/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0005.maskMove684;v37218/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove211 v37303/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v37304/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v37431/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v40975/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove324 v41041/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove344 v41581/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove384 v41630/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove430 \
    v40984/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move467 v41585/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove497 v41063/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove521 v41634/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove545 v45119/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove575 v45213/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove601 v45237/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove639 v45385/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove683"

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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
    ";;;;;;;;;;;;;;;;;v31302 v31642 v32337 v32433 v32337 v32433 v35458 v35482 v38253 v43859 v38489 \
    v43914 v38489 v43914 v40362 v44174;v31304 v31644 v32339 v32435 v32351 v32447 v35460 v35484 v38\
    243 v43845 v38468 v43887 v38480 v43901 v40354 v44162;v28458 v34932 v28689 v34974 v33330 v3917\
    8 v33575 v39334 v28568 v35277 v28821 v35328 v33368 v39256 v33653 v39425;v28436 v34931 v28667 v\
    34973 v33311 v39139 v33535 v39295 v28546 v35267 v28799 v35318 v33349 v39217 v33613 v39386;v284\
    44 v34930 v28675 v34972 v33325 v39148 v33552 v39304 v28554 v35260 v28807 v35311 v33363 v39226 \
    v33630 v39395;v28459 v34932 v28690 v34974 v33331 v39177 v33576 v39333 v28569 v35277 v28822 v35\
    328 v33369 v39255 v33654 v39424;v28451 v34931 v28682 v34973 v33319 v39129 v33544 v39285 v2856\
    1 v35267 v28814 v35318 v33357 v39207 v33622 v39376;v28263 v28320 v28541 v28784 v32203 v32324 v\
    35257 v35308 v38235 v38451 v38292 v38538 v43836 v43868 v43925 v43977;v28259 v28316 v28537 v287\
    80 v32161 v32272 v35253 v35304 v38237 v38453 v38296 v38542 v43838 v43870 v43927 v43979;v28260 \
    v28317 v28538 v28781 v32196 v32317 v35256 v35307 v38236 v38452 v38293 v38539 v43839 v43872 v43\
    929 v43981;v28262 v28319 v28540 v28783 v32170 v32291 v35254 v35305 v38234 v38450 v38291 v3853\
    7 v43835 v43867 v43924 v43976;v28264 v28321 v28542 v28785 v32185 v32306 v35255 v35306 v38237 v\
    38453 v38294 v38540 v43838 v43870 v43926 v43978;v37214 v37279 v37270 v37415 v40987 v41057 v415\
    75 v41624 v40978 v41557 v41046 v41606 v45127 v45260 v45258 v45405;v37212 v37278 v37268 v37413 \
    v40983 v41056 v41574 v41623 v40972 v41552 v41035 v41601 v45120 v45239 v45214 v45386;v37209 v37\
    273 v37265 v37410 v40959 v41010 v41553 v41602 v40979 v41554 v41047 v41603 v45125 v45224 v4524\
    4 v45394;v37208 v37274 v37264 v37409 v40988 v41058 v41572 v41621 v40957 v41550 v41008 v41599 v\
    45124 v45245 v45223 v45393;v37213 v37277 v37269 v37414 v40974 v41037 v41570 v41619 v40977 v415\
    56 v41045 v41605 v45121 v45215 v45238 v45387"

/-- Consecutive entries of Row017From000Witnesses, part 0. -/
noncomputable def Row017From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;;;;v31302/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Ma\
    skMo\
    ves.Part0001.maskMove188 v31642/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove227 v32337/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0002.maskMove259 v32433/EN.Certificate.ReplayGluingRows.Block076.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0002.maskMove284 v32337/EN.Certificate.ReplayGluingRows.Block0\
    76.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove305 v32433/EN.Certificate.ReplayGluingRow\
    s.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove334 v35458/EN.Certificate.ReplayG\
    luingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove362 v35482/EN.Certificate\
    .ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove412 v38253/EN.Cer\
    tificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove450 v4385\
    9/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove4\
    83 v38489/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.m\
    askMove509 v43914/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0004.maskMove533 v38489/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0004.maskMove555 v43914/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0004.maskMove590 v40362/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0004.maskMove619 v44174/EN.Certificate.ReplayGluingRows.Block076.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0005.maskMove667;v31304/EN.Certificate.ReplayGluingRows.Bloc\
    k076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove188 v31644/EN.Certificate.ReplayGluingR\
    ows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove227 v32339/EN.Certificate.Repla\
    yGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove259 v32435/EN.Certifica\
    te.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove284 v32351/EN.C\
    ertificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove305 v32\
    447/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMov\
    e334 v35460/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002\
    .maskMove363 v35484/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0003.maskMove413 v38243/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0003.maskMove449 v43845/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0003.maskMove482 v38468/EN.Certificate.ReplayGluingRows.Block076.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0003.maskMove509 v43887/EN.Certificate.ReplayGluingRows.Block076.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove533 v38480/EN.Certificate.ReplayGluingRows.Bl\
    ock076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove555 v43901/EN.Certificate.ReplayGluin\
    gRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove590 v40354/EN.Certificate.Rep\
    layGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove621 v44162/EN.Certifi\
    cate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove669;v28458/EN\
    .Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove194 v\
    34932/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
    ove230 v28689/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    02.maskMove262 v34974/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0002.maskMove286 v33330/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0002.maskMove312 v39178/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0002.maskMove337 v33575/EN.Certificate.ReplayGluingRows.Block076.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0002.maskMove369 v39334/EN.Certificate.ReplayGluingRows.Block076\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove419 v28568/EN.Certificate.ReplayGluingRows.\
    Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v35277/EN.Certificate.ReplayGlu\
    ingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove485 v28821/EN.Certificate.R\
    eplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove512 v35328/EN.Certi\
    ficate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove535 v33368/\
    EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove55\
    8 v39256/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove592 v33653/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove624 v39425/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0005.maskMove672;v28436/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove194 v34931/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove230 v28667/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v34973/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove286 v33311/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove313 v39139/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v33535/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove369 v39295/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove419 v285\
    46/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    453 v35267/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove485 v28799/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove512 v35318/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove535 v33349/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove559 v39217/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove592 v33613/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove624 v39386/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove672;v28444/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove194 v34930/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove230 v28675/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v34972/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove286 v3\
    3325/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve313 v39148/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove337 v33552/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove369 v39304/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove419 v28554/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove453 v35260/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove485 v28807/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove512 v35311/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove535 v33363/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove559 v39226/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove592 v33630/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove624 v39395/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove672;\
    v28459/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move194 v34932/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove231 v28690/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove262 v34974/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove287 v33331/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove313 v39177/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v33576/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove369 v39333/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove419 v28569/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v35277/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove486 v28822/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove512 v35328\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove53\
    6 v33369/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove559 v39255/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove592 v33654/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove624 v39424/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0005.maskMove672;v28451/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove194 v34931/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove231 v28682/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v34973/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove287 v33319/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove313 v39129/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v33544/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove369 v392\
    85/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    419 v28561/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove453 v35267/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove486 v28814/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove512 v35318/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove536 v33357/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove559 v39207/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove592 v33622/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove624 v39376/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove672;v28263/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove203 v28320/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v28541/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v2\
    8784/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve290 v32203/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove319 v32324/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove340 v35257/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove380 v35308/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove426 v38235/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove458 v38451/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove491 v38292/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove517 v38538/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove540 v43836/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove564 v43868/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove596 v43925/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove635 \
    v43977/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.mask\
    Move679;v28259/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove203 v28316/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove235 v28537/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove268 v28780/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove290 v32161/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove319 v32272/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v35253/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove380 v35304/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove426 v38237/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove459 v38453/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove491 v38296\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove51\
    7 v38542/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove540 v43838/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove565 v43870/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove596 v43927/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove635 v43979/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0005.maskMove679;v28260/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove203 v28317/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v28538/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v28781/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove290 v32196/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove319 v32317/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v352\
    56/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    381 v35307/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove427 v38236/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove459 v38452/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove491 v38293/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove517 v38539/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove540 v43839/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove564 v43872/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove596 v43929/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove636 v43981/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove680"

/-- Consecutive entries of Row017From000Witnesses, part 1. -/
noncomputable def Row017From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v28262/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove203 v28319/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v2\
    8540/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve268 v28783/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove290 v32170/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove319 v32291/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove340 v35254/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove380 v35305/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove426 v38234/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove458 v38450/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove491 v38291/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove517 v38537/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove540 v43835/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove564 v43867/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove596 \
    v43924/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move635 v43976/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    005.maskMove679;v28264/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove203 v28321/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove235 v28542/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove268 v28785/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove290 v32185/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove319 v32306/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v35255/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove381 v35306/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove427 v38237/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove461 v38453\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove49\
    2 v38294/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove517 v38540/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove540 v43838/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove567 v43870/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove597 v43926/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove636 v43978/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0005.maskMove680;v37214/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove212 v37279/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v37270/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v37415/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 v40987/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v410\
    57/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    344 v41575/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove385 v41624/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove431 v40978/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove467 v41557/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove496 v41046/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove521 v41606/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove544 v45127/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove576 v45260/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove601 v45258/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove639 v45405/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove684;v37212/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove212 v3\
    7278/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve241 v37268/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove272 v37413/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove295 v40983/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove324 v41056/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove344 v41574/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove385 v41623/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove431 v40972/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove468 v41552/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove496 v41035/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove521 v41601/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove544 v45120/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove578 \
    v45239/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move601 v45214/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove639 v45386/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0005.maskMove684;v37209/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove212 v37273/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove241 v37265/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v37410/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 v40959/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v41010/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove344 v41553/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove384 v41602/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove430 v40979\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove46\
    8 v41554/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove496 v41047/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove521 v41603/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove544 v45125/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove577 v45224/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove601 v45244/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove639 v45394/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove683;v37208/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove212 v37274/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v37264/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v37409/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 v409\
    88/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    325 v41058/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove344 v41572/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove385 v41621/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove431 v40957/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove468 v41550/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove496 v41008/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove521 v41599/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove544 v45124/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove578 v45245/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove601 v45223/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove639 v45393/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove684;v3\
    7213/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve212 v37277/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove241 v37269/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove272 v37414/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove295 v40974/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove325 v41037/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove344 v41570/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove385 v41619/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove431 v40977/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove467 v41556/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove496 v41045/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove521 v41605/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove544 \
    v45121/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move577 v45215/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove601 v45238/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove639 v45387/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0005.maskMove683"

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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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

end EN.Certificate.ReplayGluingRows.Block076.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block076.Rows016From000

open EN.Certificate.ReplayGluingRows.Block076
    EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 018 starting at column 000. -/
noncomputable def Row018From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;v31307 v31647 v32352 v32448 v32352 v32448 v35466 v35490 v38240 v43842 v3846\
    5 v43884 v38465 v43884 v40350 v44158;v28465 v34938 v28696 v34980 v33311 v39160 v33560 v39316 v\
    28575 v35281 v28828 v35332 v33349 v39238 v33638 v39407;v28439 v34937 v28670 v34979 v33308 v391\
    36 v33532 v39292 v28549 v35268 v28802 v35319 v33346 v39214 v33610 v39383;v28447 v34936 v28678 \
    v34978 v33310 v39145 v33549 v39301 v28557 v35261 v28810 v35312 v33348 v39223 v33627 v39392;v28\
    469 v34938 v28700 v34980 v33313 v39159 v33561 v39315 v28579 v35281 v28832 v35332 v33351 v3923\
    7 v33639 v39406;v28454 v34937 v28685 v34979 v33309 v39126 v33541 v39282 v28564 v35268 v28817 v\
    35319 v33347 v39204 v33619 v39373;v28275 v28344 v28565 v28818 v32208 v32329 v35273 v35324 v382\
    41 v38466 v38311 v38568 v43843 v43885 v43934 v43995;v28261 v28340 v28561 v28814 v32163 v32274 \
    v35267 v35318 v38243 v38468 v38315 v38572 v43845 v43887 v43937 v43998;v28268 v28341 v28562 v28\
    815 v32198 v32319 v35272 v35323 v38242 v38467 v38312 v38569 v43847 v43889 v43940 v44001;v2827\
    4 v28343 v28564 v28817 v32172 v32293 v35268 v35319 v38240 v38465 v38310 v38567 v43842 v43884 v\
    43933 v43994;v28276 v28345 v28566 v28819 v32187 v32308 v35270 v35321 v38243 v38468 v38313 v385\
    70 v43845 v43887 v43936 v43997;v37219 v37287 v37287 v37421 v40983 v41052 v41581 v41630 v40983 \
    v41581 v41052 v41630 v45120 v45251 v45251 v45399;v37218 v37286 v37285 v37420 v40982 v41051 v41\
    580 v41629 v40973 v41577 v41036 v41626 v45118 v45236 v45212 v45384;v37210 v37281 v37282 v3741\
    7 v40958 v41009 v41552 v41601 v40984 v41578 v41053 v41627 v45119 v45221 v45242 v45391;v37210 v\
    37282 v37281 v37417 v40984 v41053 v41578 v41627 v40958 v41552 v41009 v41601 v45119 v45242 v452\
    21 v45391;v37218 v37285 v37286 v37420 v40973 v41036 v41577 v41626 v40982 v41580 v41051 v41629 \
    v45118 v45212 v45236 v45384"

/-- Consecutive entries of Row018From000Witnesses, part 0. -/
noncomputable def Row018From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;;;;;v31307/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askM\
    oves.Part0001.maskMove186 v31647/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove225 v32352/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove258 v32448/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove283 v32352/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove304 v32448/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove333 v35466/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove358 v35490/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove408 v38240/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove448 v438\
    42/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    481 v38465/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove508 v43884/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove532 v38465/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove554 v43884/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove589 v40350/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove615 v44158/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0005.maskMove663;v28465/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove194 v34938/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove230 v28696/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v34980/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove286 v33311/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove312 v3\
    9160/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve337 v33560/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove369 v39316/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove419 v28575/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove453 v35281/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove485 v28828/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove512 v35332/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove535 v33349/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove558 v39238/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove592 v33638/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove624 v39407/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove672;v28439/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove194 \
    v34937/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move230 v28670/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove262 v34979/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove286 v33308/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove312 v39136/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove337 v33532/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove369 v39292/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove419 v28549/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v35268/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove485 v28802/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove512 v35319/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove535 v33346\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove55\
    8 v39214/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove592 v33610/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove624 v39383/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0005.maskMove672;v28447/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove194 v34936/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove230 v28678/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v34978/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove286 v33310/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove312 v39145/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v33549/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove369 v39301/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove419 v285\
    57/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    453 v35261/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove485 v28810/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove512 v35312/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove535 v33348/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove558 v39223/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove592 v33627/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove624 v39392/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove672;v28469/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove194 v34938/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove231 v28700/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v34980/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove287 v3\
    3313/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve312 v39159/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove337 v33561/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove369 v39315/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove419 v28579/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove453 v35281/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove486 v28832/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove512 v35332/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove536 v33351/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove558 v39237/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove592 v33639/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove624 v39406/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove672;\
    v28454/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move194 v34937/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove231 v28685/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove262 v34979/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove287 v33309/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove312 v39126/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v33541/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove369 v39282/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove419 v28564/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v35268/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove486 v28817/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove512 v35319\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove53\
    6 v33347/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove558 v39204/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove592 v33619/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove624 v39373/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0005.maskMove672;v28275/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove203 v28344/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v28565/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v28818/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove290 v32208/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove319 v32329/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v35273/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove380 v353\
    24/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    426 v38241/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove459 v38466/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove491 v38311/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove517 v38568/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove540 v43843/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove565 v43885/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove596 v43934/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove635 v43995/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove679;v28261/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove202 v28340/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v28561/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v2\
    8814/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve290 v32163/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove319 v32274/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove340 v35267/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove380 v35318/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove426 v38243/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove459 v38468/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove491 v38315/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove517 v38572/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove540 v43845/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove565 v43887/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove596 v43937/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove635 \
    v43998/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.mask\
    Move679;v28268/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove202 v28341/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove235 v28562/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove268 v28815/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove290 v32198/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove319 v32319/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v35272/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove380 v35323/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove426 v38242/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove459 v38467/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove491 v38312\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove51\
    7 v38569/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove540 v43847/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove565 v43889/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove596 v43940/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove635 v44001/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0005.maskMove679;v28274/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove203 v28343/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v28564/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v28817/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove290 v32172/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove319 v32293/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v352\
    68/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    380 v35319/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove426 v38240/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove459 v38465/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove491 v38310/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove517 v38567/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove540 v43842/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove564 v43884/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove596 v43933/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove635 v43994/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove679"

/-- Consecutive entries of Row018From000Witnesses, part 1. -/
noncomputable def Row018From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v28276/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove203 v28345/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v2\
    8566/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve268 v28819/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove290 v32187/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove319 v32308/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove340 v35270/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove380 v35321/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove426 v38243/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove461 v38468/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove492 v38313/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove517 v38570/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove540 v43845/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove567 v43887/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove597 \
    v43936/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move635 v43997/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    005.maskMove679;v37219/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove210 v37287/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove241 v37287/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove272 v37421/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v40983/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v41052/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove344 v41581/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove385 v41630/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove431 v40983/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove468 v41581\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove49\
    6 v41052/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove521 v41630/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove544 v45120/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove574 v45251/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove601 v45251/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove639 v45399/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0005.maskMove683;v37218/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove212 v37286/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v37285/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v37420/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 v40982/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v410\
    51/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    344 v41580/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove385 v41629/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove431 v40973/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove468 v41577/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove496 v41036/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove521 v41626/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove544 v45118/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove576 v45236/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove601 v45212/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove639 v45384/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove684;v37210/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove209 v3\
    7281/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve241 v37282/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove272 v37417/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove294 v40958/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove325 v41009/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove344 v41552/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove384 v41601/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove430 v40984/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove468 v41578/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove496 v41053/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove521 v41627/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove544 v45119/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove574 \
    v45221/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move601 v45242/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove639 v45391/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0005.maskMove683;v37210/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove211 v37282/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove241 v37281/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v37417/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 v40984/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v41053/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove344 v41578/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove385 v41627/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove431 v40958\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove46\
    8 v41552/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove497 v41009/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove521 v41601/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove545 v45119/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove576 v45242/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove601 v45221/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove639 v45391/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove684;v37218/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove210 v37285/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v37286/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v37420/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v409\
    73/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    325 v41036/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove344 v41577/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove385 v41626/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove430 v40982/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove468 v41580/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove496 v41051/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove521 v41629/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove544 v45118/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove574 v45212/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove601 v45236/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove639 v45384/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove683"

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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
    ";;;;;;;;;;;;;;;;;;;v21090 v33333 v21179 v33581 v21179 v33581 v21397 v34419 v21127 v33371 v2122\
    5 v33659 v21225 v33659 v21414 v34457;v21092 v33321 v21170 v33546 v21182 v33567 v21392 v34408 v\
    21112 v33359 v21202 v33624 v21219 v33645 v21409 v34446;v21093 v33327 v21175 v33554 v21184 v335\
    72 v21396 v34413 v21124 v33365 v21214 v33632 v21223 v33650 v21413 v34451;v21091 v33331 v21181 \
    v33579 v21180 v33576 v21398 v34417 v21128 v33369 v21227 v33657 v21226 v33654 v21415 v34455;v21\
    094 v33313 v21177 v33537 v21183 v33561 v21393 v34401 v21119 v33351 v21209 v33615 v21220 v3363\
    9 v21410 v34439;v23655 v32627 v33323 v39168 v23717 v32759 v33569 v39324 v23795 v32889 v33425 v\
    39493 v23863 v33005 v33725 v39675;v23659 v32628 v33328 v39171 v23719 v32760 v33573 v39327 v237\
    97 v32890 v33429 v39496 v23865 v33006 v33729 v39678;v23660 v32631 v33325 v39173 v23721 v32763 \
    v33571 v39329 v23798 v32892 v33427 v39498 v23866 v33008 v33727 v39680;v23649 v32616 v33307 v39\
    155 v23713 v32748 v33558 v39311 v23792 v32880 v33414 v39480 v23860 v32996 v33714 v39662;v2366\
    1 v32629 v33326 v39169 v23720 v32761 v33570 v39325 v23797 v32890 v33426 v39494 v23865 v33006 v\
    33726 v39676;v33315 v41125 v36159 v42126 v33563 v41180 v36412 v42388 v33419 v41261 v36212 v422\
    22 v33719 v41352 v36450 v42453;v33321 v41126 v36151 v42115 v33567 v41182 v36406 v42366 v33423 \
    v41256 v36195 v42177 v33723 v41347 v36444 v42431;v33322 v41127 v36163 v42127 v33568 v41176 v36\
    414 v42385 v33424 v41252 v36214 v42219 v33724 v41343 v36452 v42450;v33319 v41132 v36144 v4212\
    2 v33566 v41183 v36399 v42373 v33422 v41259 v36187 v42186 v33722 v41350 v36437 v42438;v33306 v\
    41129 v36155 v42128 v33557 v41170 v36410 v42378 v33413 v41241 v36210 v42212 v33713 v41332 v364\
    48 v42443"

/-- Consecutive entries of Row019From000Witnesses, part 0. -/
noncomputable def Row019From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;v21090/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.\
    Mask\
    Moves.Part0001.maskMove196 v33333/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0001.maskMove233 v21179/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0002.maskMove263 v33581/EN.Certificate.ReplayGluingRows.Block076.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0002.maskMove288 v21179/EN.Certificate.ReplayGluingRows.Bloc\
    k076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v33581/EN.Certificate.ReplayGluingR\
    ows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove338 v21397/EN.Certificate.Repla\
    yGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove370 v34419/EN.Certifica\
    te.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove420 v21127/EN.C\
    ertificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove455 v33\
    371/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMov\
    e488 v21225/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004\
    .maskMove513 v33659/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0004.maskMove537 v21225/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0004.maskMove560 v33659/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0004.maskMove593 v21414/EN.Certificate.ReplayGluingRows.Block076.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0004.maskMove625 v34457/EN.Certificate.ReplayGluingRows.Block076.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0005.maskMove673;v21092/EN.Certificate.ReplayGluingRows.Bl\
    ock076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove197 v33321/EN.Certificate.ReplayGluin\
    gRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove232 v21170/EN.Certificate.Rep\
    layGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove263 v33546/EN.Certifi\
    cate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove288 v21182/EN\
    .Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v\
    33567/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskM\
    ove338 v21392/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    02.maskMove371 v34408/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0003.maskMove421 v21112/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0003.maskMove454 v33359/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0003.maskMove487 v21202/EN.Certificate.ReplayGluingRows.Block076.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0004.maskMove513 v33624/EN.Certificate.ReplayGluingRows.Block076\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove537 v21219/EN.Certificate.ReplayGluingRows.\
    Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove560 v33645/EN.Certificate.ReplayGlu\
    ingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove593 v21409/EN.Certificate.R\
    eplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove626 v34446/EN.Certi\
    ficate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove674;v21093/\
    EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove19\
    5 v33327/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove232 v21175/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove263 v33554/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove288 v21184/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove314 v33572/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove338 v21396/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove371 v34413/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove421 v21124/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove454 v33365/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove487 v21214/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove513 v33632/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove537 v212\
    23/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    560 v33650/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove593 v21413/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove626 v34451/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0005.maskMove674;v21091/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove196 v33331/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove233 v21181/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove263 v33579/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove288 v21180/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v33576/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove338 v21398/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove372 v34417/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove422 v2\
    1128/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve455 v33369/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove488 v21227/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove513 v33657/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove537 v21226/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove560 v33654/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove593 v21415/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove627 v34455/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove675;v21094/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove195 v33313/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove232 v21177/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove264 v33537/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove288 \
    v21183/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move314 v33561/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove338 v21393/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove374 v34401/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove423 v21119/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove454 v33351/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove487 v21209/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove513 v33615/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove537 v21220/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove561 v33639/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove593 v21410/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove629 v34439\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove67\
    6;v23655/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove204 v32627/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove236 v33323/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove269 v39168/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove291 v23717/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove320 v32759/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove341 v33569/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v39324/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove428 v23795/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove462 v32889/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove493 v33425/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove518 v394\
    93/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    541 v23863/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove568 v33005/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove598 v33725/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove637 v39675/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0005.maskMove681;v23659/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove204 v32628/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v33328/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v39171/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v23719/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove320 v32760/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove341 v33573/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v3\
    9327/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve428 v23797/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove462 v32890/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove493 v33429/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove518 v39496/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove541 v23865/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove568 v33006/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove598 v33729/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove637 v39678/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove681;v23660/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove204 v32631/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v33325/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 \
    v39173/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move291 v23721/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove320 v32763/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove341 v33571/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove382 v39329/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove428 v23798/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove462 v32892/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove493 v33427/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove518 v39498/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove541 v23866/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove568 v33008/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove598 v33727\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove63\
    7 v39680/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.ma\
    skMove681;v23649/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove204 v32616/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove236 v33307/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove269 v39155/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove291 v23713/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove320 v32748/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove341 v33558/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v39311/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove428 v23792/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove462 v32880/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove493 v334\
    14/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    518 v39480/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove541 v23860/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove568 v32996/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove598 v33714/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove637 v39662/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0005.maskMove681;v23661/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove204 v32629/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v33326/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v39169/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v23720/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove320 v32761/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove341 v3\
    3570/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve382 v39325/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove428 v23797/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove463 v32890/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove494 v33426/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove518 v39494/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove541 v23865/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove569 v33006/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove599 v33726/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove637 v39676/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove681"

/-- Consecutive entries of Row019From000Witnesses, part 1. -/
noncomputable def Row019From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v33315/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove213 v41125/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 \
    v36159/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move273 v42126/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove296 v33563/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove326 v41180/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove345 v36412/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove386 v42388/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove432 v33419/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove469 v41261/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove498 v36212/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove522 v42222/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove546 v33719/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove580 v41352\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove60\
    2 v36450/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.ma\
    skMove640 v42453/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0005.maskMove685;v33321/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove213 v41126/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove242 v36151/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove273 v42115/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove297 v33567/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v41182/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove345 v36406/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove387 v42366/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove433 v33423/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove469 v412\
    56/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    498 v36195/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove522 v42177/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove546 v33723/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove580 v41347/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove602 v36444/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0005.maskMove641 v42431/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0005.maskMove686;v33322/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove213 v41127/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v36163/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove273 v42127/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove296 v33568/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v4\
    1176/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve345 v36414/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove386 v42385/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove432 v33424/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove469 v41252/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove498 v36214/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove522 v42219/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove546 v33724/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove580 v41343/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove602 v36452/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove640 v42450/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove685;v33319/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove213 \
    v41132/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move242 v36144/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove273 v42122/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove297 v33566/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove326 v41183/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove345 v36399/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove387 v42373/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove433 v33422/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove469 v41259/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove498 v36187/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove522 v42186/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove546 v33722\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove58\
    0 v41350/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove602 v36437/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0005.maskMove641 v42438/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0005.maskMove686;v33306/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove213 v41129/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove242 v36155/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove273 v42128/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove296 v33557/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v41170/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove345 v36410/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove386 v42378/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove432 v334\
    13/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    469 v41241/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove498 v36210/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove522 v42212/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove546 v33713/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove580 v41332/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove602 v36448/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0005.maskMove640 v42443/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove685"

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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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

end EN.Certificate.ReplayGluingRows.Block076.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block076.Rows016From000

open EN.Certificate.ReplayGluingRows.Block076
    EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 020 starting at column 000. -/
noncomputable def Row020From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;v21092 v33317 v21170 v33542 v21170 v33542 v21389 v34405 v21109 v33355 v211\
    99 v33620 v21199 v33620 v21406 v34443;v21094 v33318 v21177 v33550 v21172 v33543 v21391 v34406 \
    v21111 v33356 v21212 v33628 v21201 v33621 v21408 v34444;v21093 v33319 v21184 v33566 v21171 v33\
    544 v21393 v34407 v21113 v33357 v21221 v33644 v21203 v33622 v21410 v34445;v21093 v33309 v2117\
    5 v33533 v21171 v33541 v21390 v34397 v21110 v33347 v21207 v33611 v21200 v33619 v21407 v34435;v\
    23657 v32609 v33324 v39147 v23707 v32741 v33551 v39303 v23787 v32874 v33407 v39472 v23855 v329\
    90 v33707 v39654;v23659 v32610 v33328 v39150 v23709 v32742 v33555 v39306 v23789 v32875 v33411 \
    v39475 v23857 v32991 v33711 v39657;v23661 v32613 v33326 v39152 v23711 v32745 v33553 v39308 v23\
    790 v32877 v33409 v39477 v23858 v32993 v33709 v39659;v23651 v32607 v33310 v39145 v23706 v3273\
    9 v33549 v39301 v23786 v32872 v33405 v39470 v23854 v32988 v33705 v39652;v23660 v32611 v33325 v\
    39148 v23710 v32743 v33552 v39304 v23789 v32875 v33408 v39473 v23857 v32991 v33708 v39655;v333\
    17 v41122 v36161 v42124 v33542 v41154 v36406 v42366 v33398 v41207 v36206 v42201 v33698 v41298 \
    v36444 v42431;v33321 v41122 v36151 v42110 v33546 v41154 v36403 v42360 v33402 v41205 v36192 v42\
    171 v33702 v41296 v36441 v42425;v33322 v41123 v36163 v42125 v33547 v41153 v36408 v42364 v3340\
    3 v41204 v36208 v42199 v33703 v41295 v36446 v42429;v33320 v41124 v36146 v42117 v33545 v41155 v\
    36397 v42361 v33401 v41206 v36185 v42180 v33701 v41297 v36435 v42426;v33309 v41123 v36157 v421\
    25 v33541 v41152 v36405 v42362 v33397 v41202 v36205 v42197 v33697 v41293 v36443 v42427"

/-- Consecutive entries of Row020From000Witnesses, part 0. -/
noncomputable def Row020From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;v21092/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .Mas\
    kMoves.Part0001.maskMove200 v33317/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove233 v21170/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove264 v33542/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove288 v21170/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove315 v33542/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove338 v21389/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove370 v34405/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove420 v21109/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove455 v3\
    3355/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve488 v21199/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove513 v33620/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove537 v21199/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove560 v33620/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove593 v21406/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove625 v34443/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove673;v21094/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove200 v33318/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove233 v21177/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove263 v33550/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove288 v21172/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove315 \
    v33543/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move338 v21391/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove370 v34406/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove420 v21111/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove455 v33356/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove488 v21212/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove513 v33628/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove537 v21201/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove560 v33621/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove593 v21408/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove625 v34444/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove673;v21093\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove19\
    8 v33319/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove233 v21184/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove264 v33566/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove288 v21171/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove314 v33544/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove338 v21393/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove372 v34407/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove422 v21113/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove455 v33357/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove488 v21221/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove513 v33644/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove537 v212\
    03/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    560 v33622/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove593 v21410/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove627 v34445/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0005.maskMove675;v21093/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove200 v33309/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove232 v21175/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove264 v33533/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove288 v21171/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove315 v33541/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove338 v21390/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove372 v34397/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove423 v2\
    1110/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve455 v33347/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove487 v21207/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove513 v33611/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove537 v21200/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove560 v33619/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove593 v21407/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove627 v34435/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove676;v23657/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove205 v32609/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v33324/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 v39147/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 \
    v23707/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move320 v32741/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove341 v33551/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove382 v39303/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove428 v23787/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove462 v32874/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove493 v33407/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove518 v39472/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove541 v23855/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove568 v32990/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove598 v33707/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove637 v39654\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove68\
    1;v23659/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove205 v32610/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove236 v33328/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove270 v39150/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove291 v23709/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove320 v32742/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove341 v33555/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v39306/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove428 v23789/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove462 v32875/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove493 v33411/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove518 v394\
    75/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    541 v23857/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove568 v32991/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove598 v33711/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove637 v39657/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0005.maskMove681;v23661/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove205 v32613/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v33326/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 v39152/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v23711/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove320 v32745/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove341 v33553/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v3\
    9308/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve428 v23790/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove462 v32877/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove493 v33409/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove518 v39477/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove541 v23858/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove568 v32993/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove598 v33709/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove637 v39659/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove681;v23651/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove204 v32607/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v33310/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 \
    v39145/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move291 v23706/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove320 v32739/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove341 v33549/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove382 v39301/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove428 v23786/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove462 v32872/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove493 v33405/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove518 v39470/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove541 v23854/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove568 v32988/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove598 v33705\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove63\
    7 v39652/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.ma\
    skMove681;v23660/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove205 v32611/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove236 v33325/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove270 v39148/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove291 v23710/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove320 v32743/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove341 v33552/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v39304/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove428 v23789/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove463 v32875/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove494 v334\
    08/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    518 v39473/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove541 v23857/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove569 v32991/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove599 v33708/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove637 v39655/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0005.maskMove681;v33317/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove214 v41122/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v36161/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v42124/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove296 v33542/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v41154/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove345 v3\
    6406/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve386 v42366/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove432 v33398/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove469 v41207/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove498 v36206/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove522 v42201/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove546 v33698/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove580 v41298/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove602 v36444/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove640 v42431/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove685"

/-- Consecutive entries of Row020From000Witnesses, part 1. -/
noncomputable def Row020From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v33321/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove214 v41122/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 \
    v36151/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move274 v42110/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove297 v33546/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove326 v41154/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove346 v36403/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove386 v42360/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove432 v33402/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove469 v41205/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove498 v36192/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove522 v42171/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove546 v33702/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove580 v41296\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove60\
    2 v36441/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.ma\
    skMove640 v42425/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0005.maskMove685;v33322/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove214 v41123/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove242 v36163/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove274 v42125/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove296 v33547/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v41153/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove345 v36408/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove386 v42364/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove432 v33403/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove469 v412\
    04/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    498 v36208/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove522 v42199/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove546 v33703/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove580 v41295/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove602 v36446/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0005.maskMove640 v42429/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0005.maskMove685;v33320/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove214 v41124/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v36146/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove273 v42117/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove297 v33545/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v4\
    1155/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve346 v36397/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove387 v42361/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove432 v33401/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove469 v41206/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove498 v36185/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove522 v42180/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove546 v33701/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove580 v41297/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove602 v36435/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove641 v42426/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove685;v33309/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove213 \
    v41123/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move244 v36157/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove273 v42125/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove297 v33541/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove326 v41152/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove345 v36405/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove386 v42362/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove432 v33397/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove469 v41202/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove498 v36205/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove522 v42197/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove546 v33697\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove58\
    0 v41293/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove602 v36443/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0005.maskMove640 v42427/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0005.maskMove685"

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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
    ";;;;;;;;;;;;;;;;;;;;;v21099 v33324 v21178 v33551 v21178 v33551 v21395 v34411 v21123 v33362 v21\
    213 v33629 v21213 v33629 v21412 v34449;v21097 v33325 v21186 v33571 v21175 v33552 v21396 v3441\
    2 v21125 v33363 v21224 v33649 v21214 v33630 v21413 v34450;v21098 v33310 v21176 v33534 v21177 v\
    33549 v21391 v34398 v21118 v33348 v21208 v33612 v21212 v33627 v21408 v34436;v23651 v32592 v333\
    10 v39138 v23700 v32724 v33534 v39294 v23780 v32858 v33390 v39463 v23848 v32974 v33690 v39645;\
    v23652 v32593 v33314 v39141 v23701 v32725 v33538 v39297 v23781 v32859 v33394 v39466 v23849 v32\
    975 v33694 v39648;v23654 v32596 v33312 v39143 v23703 v32728 v33536 v39299 v23783 v32862 v3339\
    2 v39468 v23851 v32978 v33692 v39650;v23650 v32590 v33308 v39136 v23699 v32722 v33532 v39292 v\
    23779 v32856 v33388 v39461 v23847 v32972 v33688 v39643;v23653 v32594 v33311 v39139 v23702 v327\
    26 v33535 v39295 v23782 v32860 v33391 v39464 v23850 v32976 v33691 v39646;v33309 v41131 v36157 \
    v42129 v33533 v41162 v36399 v42373 v33389 v41226 v36201 v42207 v33689 v41317 v36437 v42438;v33\
    313 v41133 v36150 v42111 v33537 v41164 v36397 v42361 v33393 v41224 v36191 v42172 v33693 v4131\
    5 v36435 v42426;v33314 v41129 v36158 v42128 v33538 v41160 v36400 v42371 v33394 v41223 v36202 v\
    42205 v33694 v41314 v36438 v42436;v33312 v41134 v36145 v42118 v33536 v41165 v36396 v42368 v333\
    92 v41225 v36184 v42181 v33692 v41316 v36434 v42433;v33308 v41127 v36156 v42127 v33532 v41158 \
    v36398 v42369 v33388 v41221 v36200 v42203 v33688 v41312 v36436 v42434"

/-- Consecutive entries of Row021From000Witnesses, part 0. -/
noncomputable def Row021From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;v21099/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b\
    7.Ma\
    skMoves.Part0001.maskMove198 v33324/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove233 v21178/EN.Certificate.ReplayGluingRows.Block076.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0002.maskMove263 v33551/EN.Certificate.ReplayGluingRows.Block076.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove288 v21178/EN.Certificate.ReplayGluingRows.Bl\
    ock076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v33551/EN.Certificate.ReplayGluin\
    gRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove338 v21395/EN.Certificate.Rep\
    layGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove370 v34411/EN.Certifi\
    cate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove420 v21123/EN\
    .Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove455 v\
    33362/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskM\
    ove488 v21213/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    04.maskMove513 v33629/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0004.maskMove537 v21213/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0004.maskMove560 v33629/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0004.maskMove593 v21412/EN.Certificate.ReplayGluingRows.Block076.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0004.maskMove625 v34449/EN.Certificate.ReplayGluingRows.Block076\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove673;v21097/EN.Certificate.ReplayGluingRows.\
    Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove198 v33325/EN.Certificate.ReplayGlu\
    ingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove233 v21186/EN.Certificate.R\
    eplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove264 v33571/EN.Certi\
    ficate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove288 v21175/\
    EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove31\
    6 v33552/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove338 v21396/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove373 v34412/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove422 v21125/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove455 v33363/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove488 v21224/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove513 v33649/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove537 v21214/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove561 v33630/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove593 v21413/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove628 v34450/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove675;v210\
    98/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    199 v33310/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove232 v21176/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove264 v33534/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove288 v21177/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove316 v33549/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove338 v21391/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove374 v34398/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove423 v21118/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove454 v33348/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove487 v21208/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove513 v33612/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove537 v2\
    1212/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve561 v33627/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove593 v21408/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove629 v34436/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0005.maskMove676;v23651/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove205 v32592/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v33310/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 v39138/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v23700/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove320 v32724/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove341 v33534/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v39294/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove428 \
    v23780/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move462 v32858/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove493 v33390/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove518 v39463/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove541 v23848/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove568 v32974/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove598 v33690/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove637 v39645/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove681;v23652/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove205 v32593/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v33314/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 v39141\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove29\
    1 v23701/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove320 v32725/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove341 v33538/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove382 v39297/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove428 v23781/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove462 v32859/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove493 v33394/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove518 v39466/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove541 v23849/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove568 v32975/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove598 v33694/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove637 v396\
    48/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove\
    681;v23654/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove205 v32596/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove236 v33312/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove270 v39143/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove291 v23703/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove320 v32728/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove341 v33536/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v39299/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove428 v23783/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove462 v32862/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove493 v33392/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove518 v3\
    9468/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve541 v23851/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove568 v32978/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove598 v33692/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove637 v39650/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0005.maskMove681;v23650/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove205 v32590/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v33308/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 v39136/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v23699/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove320 v32722/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove341 v33532/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 \
    v39292/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move428 v23779/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove462 v32856/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove493 v33388/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove518 v39461/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove541 v23847/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove568 v32972/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove598 v33688/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove637 v39643/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove681;v23653/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove205 v32594/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v33311\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove27\
    0 v39139/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove291 v23702/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove320 v32726/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove341 v33535/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove382 v39295/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove428 v23782/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove462 v32860/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove493 v33391/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove518 v39464/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove541 v23850/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove568 v32976/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove598 v336\
    91/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    637 v39646/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.\
    maskMove681;v33309/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove214 v41131/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove242 v36157/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove274 v42129/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove297 v33533/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v41162/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove345 v36399/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove386 v42373/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove432 v33389/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove469 v41226/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove498 v3\
    6201/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve522 v42207/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove546 v33689/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove580 v41317/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove602 v36437/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0005.maskMove640 v42438/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0005.maskMove685;v33313/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove214 v41133/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v36150/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v42111/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove297 v33537/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v41164/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove345 \
    v36397/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move386 v42361/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove433 v33393/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove469 v41224/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove498 v36191/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove522 v42172/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove546 v33693/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove580 v41315/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove602 v36435/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove640 v42426/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove686"

/-- Consecutive entries of Row021From000Witnesses, part 1. -/
noncomputable def Row021From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v33314/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove214 v41129\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove24\
    4 v36158/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove274 v42128/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove297 v33538/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove326 v41160/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove345 v36400/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove386 v42371/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove432 v33394/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove469 v41223/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove498 v36202/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove522 v42205/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove546 v33694/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove580 v413\
    14/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    602 v36438/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.\
    maskMove640 v42436/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0005.maskMove685;v33312/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove214 v41134/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove244 v36145/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove273 v42118/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove297 v33536/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v41165/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove345 v36396/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove386 v42368/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove432 v33392/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove469 v4\
    1225/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve498 v36184/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove522 v42181/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove546 v33692/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove580 v41316/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove602 v36434/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0005.maskMove640 v42433/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove685;v33308/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove214 v41127/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove244 v36156/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v42127/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove297 v33532/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 \
    v41158/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move345 v36398/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove386 v42369/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove432 v33388/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove469 v41221/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove498 v36200/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove522 v42203/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove546 v33688/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove580 v41312/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove602 v36436/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove640 v42434/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove685"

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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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

end EN.Certificate.ReplayGluingRows.Block076.Rows016From000
end
